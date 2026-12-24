#!/usr/bin/env python3
"""
T-7719 deterministic pure-stdlib experiment for ECDLP.R981.H3.

The script certifies two inline synthetic short Weierstrass curves with a = 0
(32-bit and 64-bit prime fields), certifies that each group E(F_p) has prime
order r via a nonzero point G with [r]G = O and the Hasse bound, and then
simulates the finite Bellare-Neven q-slot counting model with uniform and skewed
accepting-count profiles.

For every sampled successful fork, an actual EC-Schnorr rewinding extractor is
invoked.  The extractor receives only public values Q, the two transcripts
(shared R, distinct challenges e1 != e2, responses s1, s2), and the group order
r; it never receives the secret scalar x.  Every extracted key x_hat is checked
by the elliptic-curve equation [x_hat]G = Q.
"""

import hashlib
import json
import math
from fractions import Fraction


# ---------------------------------------------------------------------------
# Inline synthetic curves (a = 0, y^2 = x^3 + b over F_p).
# Both p and r are prime, G is nonzero, [r]G = O, and the Hasse bound plus
# 2*r > p + 1 + 2*(isqrt(p)+1) certifies that #E(F_p) = r exactly.
# ---------------------------------------------------------------------------
CURVES = [
    {
        "label": "synth32",
        "bits": 32,
        "p": 2884404661,
        "a": 0,
        "b": 6,
        "r": 2884300249,
        "G": (2, 662374092),
        "seed": 0x7719_0032,
    },
    {
        "label": "synth64",
        "bits": 64,
        "p": 14243149334726729539,
        "a": 0,
        "b": 10,
        "r": 14243149327181373481,
        "G": (3, 5838337825684854835),
        "seed": 0x7719_0064,
    },
]


# ---------------------------------------------------------------------------
# Deterministic primality certificate (Miller-Rabin bases valid for x < 2^64).
# ---------------------------------------------------------------------------
def is_prime_u64(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic for all unsigned 64-bit integers.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


# ---------------------------------------------------------------------------
# Elliptic-curve arithmetic in Jacobian coordinates for y^2 = x^3 + b (a = 0).
# ---------------------------------------------------------------------------
def jac_double(P, p):
    if P is None:
        return None
    X, Y, Z = P
    if Y == 0 or Z == 0:
        return None
    A = (X * X) % p
    B = (Y * Y) % p
    C = (B * B) % p
    D = (2 * (((X + B) * (X + B) - A - C) % p)) % p
    E = (3 * A) % p
    F = (E * E) % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    Z1Z1 = (Z1 * Z1) % p
    Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p
    U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 % p) * Z2Z2 % p
    S2 = (Y2 * Z1 % p) * Z1Z1 % p
    if U1 == U2:
        if S1 == S2:
            return jac_double(P, p)
        return None
    H = (U2 - U1) % p
    I = (2 * H) % p
    I2 = (I * I) % p
    J = (H * I2) % p
    rr = (2 * (S2 - S1)) % p
    V = (U1 * I2) % p
    X3 = (rr * rr - J - 2 * V) % p
    Y3 = (rr * (V - X3) - 2 * S1 * J) % p
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) % p) * H % p
    return (X3, Y3, Z3)


def jac_mul(k, P_aff, p):
    """Return Jacobian representation of [k]P, or None for infinity."""
    if k == 0 or P_aff is None:
        return None
    k = int(k)
    if k < 0:
        k = -k
        P_aff = (P_aff[0], (-P_aff[1]) % p)
    R = None
    Q = (P_aff[0], P_aff[1], 1)
    while k:
        if k & 1:
            R = jac_add(R, Q, p)
        Q = jac_double(Q, p)
        k >>= 1
    return R


def jac_to_aff(P, p):
    if P is None:
        return None
    X, Y, Z = P
    if Z % p == 0:
        return None
    zi = pow(Z % p, -1, p)
    zi2 = (zi * zi) % p
    return ((X % p) * zi2 % p, (Y % p) * zi2 % p * zi % p)


def jac_matches_aff(P, Q_aff, p):
    if P is None or Q_aff is None:
        return False
    X, Y, Z = P
    Z %= p
    if Z == 0:
        return False
    z2 = (Z * Z) % p
    z3 = (z2 * Z) % p
    return (X % p) == (Q_aff[0] * z2) % p and (Y % p) == (Q_aff[1] * z3) % p


def aff_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 % p) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def certify_curve(c):
    p, r, G = c["p"], c["r"], c["G"]
    a, b = c["a"], c["b"]
    checks = {
        "p_prime": is_prime_u64(p),
        "r_prime": is_prime_u64(r),
        "discriminant_nonzero": (4 * a * a * a + 27 * b * b) % p != 0,
        "G_on_curve": on_curve(G, a, b, p) and G is not None,
        "rG_is_infinity": jac_mul(r, G, p) is None,
        "r_gt_one": r > 1,
        "hasse_prime_order_certificate": 2 * r > p + 1 + 2 * (math.isqrt(p) + 1),
    }
    c["cert"] = checks
    return all(checks.values())


def hash_scalar(label, modulus):
    h = hashlib.sha256(label.encode("utf-8")).digest()
    return int.from_bytes(h, "big") % (modulus - 1) + 1


# ---------------------------------------------------------------------------
# Deterministic SplitMix64 sampler (bit-exact across Python platforms).
# ---------------------------------------------------------------------------
class SplitMix64:
    def __init__(self, seed):
        self.state = seed & ((1 << 64) - 1)

    def next_u64(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        return (z ^ (z >> 31)) & ((1 << 64) - 1)


# ---------------------------------------------------------------------------
# Bellare-Neven rewinding extractor.
# It receives only public data and the two transcripts; x is never an argument.
# ---------------------------------------------------------------------------
def extract_x_hat(Q_public, R1, e1, s1, R2, e2, s2, r):
    if R1 != R2 or e1 == e2:
        return None
    denom = (e1 - e2) % r
    if denom == 0:
        return None
    return ((s1 - s2) % r) * pow(denom, -1, r) % r


def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main():
    H = 4096          # challenge space size h
    M = 32            # tapes per query slot
    ALPHA_HALF = H // 2
    QS = (1, 4, 16, 64)
    TRIALS = 12000    # deterministic Monte Carlo trials per curve/q/profile cell

    curves_ok = True
    certified_count = 0
    for c in CURVES:
        if certify_curve(c):
            certified_count += 1
        else:
            curves_ok = False

    cell_ids = []
    cell_bits = []
    cell_q = []
    cell_profile = []
    cell_acc = []
    cell_bound = []
    cell_frk_pred = []
    cell_frk_emp = []
    cell_z = []
    cell_forks = []
    cell_trials = []
    cell_extracted = []
    cell_verified = []
    cell_var_excess_num = []
    cell_gap_exact = []
    cell_strict_excess = []

    total_extracted = 0
    total_verified = 0
    formula_checks_ok = curves_ok
    sampled_sig_ok = True
    sampled_sig_checks = 0
    max_abs_z = 0.0

    uniform_pred_by_q = {}
    uniform_pool_forks_by_q = {q: 0 for q in QS}
    uniform_pool_trials_by_q = {q: 0 for q in QS}
    skew_strict_q_ge_2 = True
    skew_q1_matches_uniform = True

    for c in CURVES:
        p, r, G = c["p"], c["r"], c["G"]
        bits = c["bits"]
        label = c["label"]
        # Synthetic secret known only to the signing-oracle simulator.
        x = hash_scalar("T-7719-secret-%s" % label, r)
        Q = jac_to_aff(jac_mul(x, G, p), p)
        c["Q"] = Q

        # Per-curve nonce/commitment cache for each (tape, slot) pair.
        nonce_cache = {}

        def commitment(tape_idx, slot_idx):
            key = (tape_idx, slot_idx)
            val = nonce_cache.get(key)
            if val is None:
                k = hash_scalar(
                    "T-7719-nonce-%s-%d-%d" % (label, tape_idx, slot_idx), r
                )
                R = jac_to_aff(jac_mul(k, G, p), p)
                val = (k, R)
                nonce_cache[key] = val
            return val

        for q in QS:
            c_count = ALPHA_HALF // q  # integer since q divides 2048
            q_c = q * c_count          # = 2048, so acc = 1/2 for every q
            if q_c != ALPHA_HALF or q * c_count > H:
                formula_checks_ok = False

            for profile in ("uniform", "skew"):
                # Exact combinatorial counts for every (slot, tape) cell.
                # Uniform: a[i][t] = c_count everywhere.
                # Skew:    a[t % q][t] = q*c_count, all other slots 0.
                S = 0
                F = 0
                sum_sq = 0
                for t in range(M):
                    for i in range(q):
                        a_it = c_count if profile == "uniform" else (
                            q_c if i == (t % q) else 0
                        )
                        S += a_it
                        F += a_it * (a_it - 1)
                        sum_sq += a_it * a_it

                acc_frac = Fraction(S, M * H)
                bound_frac = acc_frac * (acc_frac / q - Fraction(1, H))
                frk_frac = Fraction(F, M * H * H)
                acc_float = float(acc_frac)
                bound_float = float(bound_frac)
                frk_float = float(frk_frac)

                # Exact identities of ECDLP.R981.H3 / H2.
                if profile == "uniform":
                    attained = (
                        frk_frac
                        == acc_frac * (acc_frac / q - Fraction(1, H))
                    )
                    if not attained:
                        formula_checks_ok = False
                    if q >= 2 and c_count >= 1:
                        gap = (
                            acc_frac * (acc_frac - Fraction(1, H)) - frk_frac
                        )
                        expected_gap = acc_frac * acc_frac * (
                            1 - Fraction(1, q)
                        )
                        if gap != expected_gap or not (frk_frac < acc_frac * (acc_frac - Fraction(1, H))):
                            formula_checks_ok = False
                    uniform_pred_by_q[q] = frk_frac
                else:
                    if q == 1:
                        if frk_frac != uniform_pred_by_q[q] or not (acc_frac == Fraction(1, 2)):
                            skew_q1_matches_uniform = False
                    else:
                        if not (frk_frac > bound_frac):
                            skew_strict_q_ge_2 = False

                var_excess_num = q * M * sum_sq - S * S
                if var_excess_num != 0 and profile == "uniform":
                    formula_checks_ok = False
                if profile == "skew" and q >= 2 and var_excess_num <= 0:
                    formula_checks_ok = False
                if profile == "skew" and q == 1 and var_excess_num != 0:
                    formula_checks_ok = False
                gap_exact = frk_frac - bound_frac
                variance_identity = gap_exact == Fraction(
                    var_excess_num, q * M * M * H * H
                )
                if not variance_identity:
                    formula_checks_ok = False
                strict_excess = gap_exact > 0

                # Deterministic empirical sampling of ordered challenge pairs.
                rng = SplitMix64(c["seed"] ^ (q << 17) ^ (0x51 if profile == "skew" else 0xA7))
                shifts = [(t * 131) % H for t in range(M)]
                forks = 0
                extracted = 0
                verified = 0
                sig_checks_this_cell = 0

                for _ in range(TRIALS):
                    tape_idx = rng.next_u64() % M
                    e1 = rng.next_u64() % H
                    e2 = rng.next_u64() % H
                    val1 = (e1 + shifts[tape_idx]) % H
                    val2 = (e2 + shifts[tape_idx]) % H
                    if val1 >= q_c or val2 >= q_c:
                        continue
                    if profile == "uniform":
                        slot1 = val1 // c_count
                        slot2 = val2 // c_count
                    else:
                        slot1 = tape_idx % q
                        slot2 = tape_idx % q
                    if slot1 != slot2 or e1 == e2:
                        continue
                    forks += 1

                    # Actual Schnorr transcripts sharing R at the forked slot.
                    k, R = commitment(tape_idx, slot1)
                    s1 = (k + e1 * x) % r
                    s2 = (k + e2 * x) % r

                    # For a small deterministic sample, verify the raw Schnorr
                    # verification equations [s]G = R + [e]Q directly.
                    if sig_checks_this_cell < 2:
                        lhs1 = jac_to_aff(jac_mul(s1, G, p), p)
                        rhs1 = aff_add(R, jac_to_aff(jac_mul(e1, Q, p), p), p)
                        lhs2 = jac_to_aff(jac_mul(s2, G, p), p)
                        rhs2 = aff_add(R, jac_to_aff(jac_mul(e2, Q, p), p), p)
                        sampled_sig_checks += 1
                        sig_checks_this_cell += 1
                        if lhs1 != rhs1 or lhs2 != rhs2:
                            sampled_sig_ok = False

                    # Secret-free extraction: only public Q, R, e, s, r enter.
                    x_hat = extract_x_hat(Q, R, e1, s1, R, e2, s2, r)
                    if x_hat is not None:
                        extracted += 1
                        if jac_matches_aff(jac_mul(x_hat, G, p), Q, p):
                            verified += 1

                emp = forks / TRIALS
                pred = frk_float
                se = math.sqrt(max(pred * (1.0 - pred), 1e-18) / TRIALS)
                z = (emp - pred) / se
                max_abs_z = max(max_abs_z, abs(z))
                if extracted != forks or verified != extracted:
                    formula_checks_ok = False

                total_extracted += extracted
                total_verified += verified

                if profile == "uniform":
                    uniform_pool_forks_by_q[q] += forks
                    uniform_pool_trials_by_q[q] += TRIALS

                cell_id = "%s_q%d_%s" % (label, q, profile)
                cell_ids.append(cell_id)
                cell_bits.append(bits)
                cell_q.append(q)
                cell_profile.append(profile)
                cell_acc.append(round(acc_float, 10))
                cell_bound.append(round(bound_float, 10))
                cell_frk_pred.append(round(frk_float, 10))
                cell_frk_emp.append(round(emp, 10))
                cell_z.append(round(z, 5))
                cell_forks.append(forks)
                cell_trials.append(TRIALS)
                cell_extracted.append(extracted)
                cell_verified.append(verified)
                cell_var_excess_num.append(var_excess_num)
                cell_gap_exact.append(round(float(gap_exact), 10))
                cell_strict_excess.append(bool(strict_excess))

    # Uniform 1/q scaling diagnostics (exact model and pooled empirical data).
    log_q = [math.log(q) for q in QS]
    exact_log_rates = [
        math.log(float(uniform_pred_by_q[q])) for q in QS
    ]
    pooled_emp_rates = [
        uniform_pool_forks_by_q[q] / uniform_pool_trials_by_q[q]
        for q in QS
    ]
    empirical_log_rates = [math.log(v) for v in pooled_emp_rates]
    exact_slope = ols_slope(log_q, exact_log_rates)
    empirical_slope = ols_slope(log_q, empirical_log_rates)

    uniform_decay_confirmed = (
        -1.25 <= empirical_slope <= -0.80
        and -1.15 <= exact_slope <= -0.90
        and all(
            pooled_emp_rates[i] > pooled_emp_rates[i + 1]
            for i in range(len(QS) - 1)
        )
    )
    within_4sigma_all = max_abs_z < 4.0
    all_verified = total_extracted > 0 and total_verified == total_extracted
    ok = (
        curves_ok
        and formula_checks_ok
        and all_verified
        and sampled_sig_ok
        and within_4sigma_all
        and uniform_decay_confirmed
        and skew_strict_q_ge_2
        and skew_q1_matches_uniform
    )

    result = {
        "ECDLP_RESULT_JSON": True,
        "ok": bool(ok),
        "lean_theorem": "ECDLP.R981.H3",
        "lean_axioms": "propext,Classical.choice,Quot.sound",
        "curves_certified": certified_count,
        "curve_count": len(CURVES),
        "p32": CURVES[0]["p"],
        "r32": CURVES[0]["r"],
        "p64": CURVES[1]["p"],
        "r64": CURVES[1]["r"],
        "hasse_group_orders_equal_r": bool(curves_ok),
        "h": H,
        "M": M,
        "challenge_space": H,
        "trials_per_cell": TRIALS,
        "cells_total": len(cell_ids),
        "formula_checks_ok": bool(formula_checks_ok),
        "sampled_signature_checks_total": sampled_sig_checks,
        "sampled_signature_checks_ok": bool(sampled_sig_ok),
        "total_forks": int(sum(cell_forks)),
        "total_extracted": total_extracted,
        "total_verified": total_verified,
        "verification_fraction": (
            total_verified / total_extracted if total_extracted else 0.0
        ),
        "all_extracted_keys_verified": bool(all_verified),
        "secret_key_passed_to_extractor": False,
        "max_abs_z": round(max_abs_z, 5),
        "within_4sigma_all": bool(within_4sigma_all),
        "uniform_exact_log_slope": round(exact_slope, 6),
        "uniform_empirical_log_slope": round(empirical_slope, 6),
        "uniform_q1_pooled_emp": round(pooled_emp_rates[0], 10),
        "uniform_q4_pooled_emp": round(pooled_emp_rates[1], 10),
        "uniform_q16_pooled_emp": round(pooled_emp_rates[2], 10),
        "uniform_q64_pooled_emp": round(pooled_emp_rates[3], 10),
        "uniform_q1_exact_frk": round(float(uniform_pred_by_q[1]), 10),
        "uniform_q4_exact_frk": round(float(uniform_pred_by_q[4]), 10),
        "uniform_q16_exact_frk": round(float(uniform_pred_by_q[16]), 10),
        "uniform_q64_exact_frk": round(float(uniform_pred_by_q[64]), 10),
        "uniform_1_over_q_confirmed": bool(uniform_decay_confirmed),
        "skew_strict_excess_all_q_ge_2": bool(skew_strict_q_ge_2),
        "skew_q1_equals_uniform": bool(skew_q1_matches_uniform),
        "cell_id": cell_ids,
        "cell_curve_bits": cell_bits,
        "cell_q": cell_q,
        "cell_profile": cell_profile,
        "cell_acc": cell_acc,
        "cell_bound_pred": cell_bound,
        "cell_frk_pred": cell_frk_pred,
        "cell_frk_emp": cell_frk_emp,
        "cell_z": cell_z,
        "cell_forks": cell_forks,
        "cell_trials": cell_trials,
        "cell_extracted": cell_extracted,
        "cell_verified": cell_verified,
        "cell_variance_excess_num": cell_var_excess_num,
        "cell_frk_minus_bound_exact": cell_gap_exact,
        "cell_strict_excess": cell_strict_excess,
    }

    # Human-readable summary before the final machine-readable line.
    print("T-7719 Bellare-Neven 1/q tightness-loss calibration")
    print("curves certified: %d/2 (32-bit and 64-bit, prime orders certified)"
          % certified_count)
    print("h=%d M=%d trials/cell=%d" % (H, M, TRIALS))
    print("exact uniform log-log slope = %.6f, empirical pooled slope = %.6f"
          % (exact_slope, empirical_slope))
    print("extracted keys verified [x_hat]G=Q: %d/%d"
          % (total_verified, total_extracted))
    print("sampled raw Schnorr checks: %d (ok=%s)"
          % (sampled_sig_checks, sampled_sig_ok))
    print("max |z| over 16 cells: %.5f" % max_abs_z)
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
