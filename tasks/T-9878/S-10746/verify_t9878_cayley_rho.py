#!/usr/bin/env python3
r"""
T-9878 (D-09): Falsifiable test of Cayley jump-set structure in Teske r-adding
Pollard-rho walks X_{t+1} = X_t + [c_{h(X_t)}]P across 3 freshly certified
general prime-order curves (k in {18, 20, 22}) x J in {16, 32} (6 cells,
50 paired seeded trials per cell):
  - Arm A (Uniform)     : c_j drawn uniformly without replacement from [1, r-1]
  - Arm B (Dyadic 2^j)  : c_j = 2^j mod r for 0 <= j < J
  - Arm C (Small-span)  : c_j in {+-1, +-2, ..., +-(J/2)} mod r

Uses exact Brent cycle detection on the pure Cayley walk f_C(X) = X + [c_{h(X)}]P
for exact (mu, lambda, S = mu + lambda), plus a paired blind Q-walk on the
identical functional graph f_C to verify 100% of recovered discrete logs via
strictly unreduced [n]P == Q and measure disjoint/trivial collision rates.

Pure Python stdlib, deterministic SEED = 9878, flat timing-free ECDLP_RESULT_JSON.
Scope: jump-set expansion and collision dynamics within Theta(sqrt(r)) Pollard rho;
makes no general o(sqrt(r)) ECDLP claim.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9878
KS = (18, 20, 22)
JS = (16, 32)
TRIALS = 100
BOOT_RESAMPLES = 2000


# ---------------------------------------------------------------------------
# Primality & strictly unreduced short-Weierstrass EC arithmetic (a = 1)
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add (NO k %= r anywhere)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def bsgs_order_in_hasse(P, a: int, p: int):
    """
    Find all candidate orders N in the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    satisfying [N]P == O via baby-step giant-step.
    """
    w = 2 * math.isqrt(p) + 2
    lo = p + 1 - w
    hi = p + 1 + w
    span = hi - lo + 1
    m = math.isqrt(span) + 1

    baby = {}
    cur = None
    for j in range(m):
        neg_cur = ec_neg(cur, p)
        if neg_cur not in baby:
            baby[neg_cur] = j
        cur = ec_add(cur, P, a, p)

    step = cur  # +[m]P
    gamma = ec_mul_unreduced(lo, P, a, p)
    cands = []
    for i in range(m + 2):
        if gamma in baby:
            N = lo + i * m + baby[gamma]
            if lo <= N <= hi:
                cands.append(N)
        gamma = ec_add(gamma, step, a, p)
    return cands


def certify_prime_curve(k: int):
    """
    Certify a fresh prime-order general short-Weierstrass curve E/F_p: y^2 = x^3 + x + b
    with p near 2^k, j not in {0, 1728}, prime order r verified Hasse-unique
    (2*r > p + 1 + 2*isqrt(p)) and strictly unreduced [r]P = O, [r-1]P = -P.
    """
    p = (1 << k) - 1
    while not is_prime(p):
        p -= 2
    a = 1
    for b in range(2, 5000):
        disc = (4 * a * a * a + 27 * b * b) % p
        if disc == 0:
            continue
        j_inv = (1728 * 4 * a * a * a * pow(disc, -1, p)) % p
        if j_inv in (0, 1728 % p):
            continue
        # Find a point P
        P = None
        for x in range(1, 200):
            y = mod_sqrt((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        cands = bsgs_order_in_hasse(P, a, p)
        if len(cands) != 1:
            continue
        r = cands[0]
        if not (is_prime(r) and r != p and r.bit_length() >= k):
            continue
        # Strict Hasse uniqueness + unreduced certification
        assert abs(p + 1 - r) <= 2 * math.isqrt(p)
        assert 2 * r > p + 1 + 2 * math.isqrt(p)
        if ec_mul_unreduced(r, P, a, p) is None and ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p):
            return p, a, b, r, j_inv, P
    raise RuntimeError(f"Failed to certify {k}-bit curve")


# ---------------------------------------------------------------------------
# Partition Hash & Cayley Jump-Set Constructors
# ---------------------------------------------------------------------------
def splitmix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return z ^ (z >> 31)


def build_jump_table(arm: str, J: int, P, a: int, p: int, r: int, rng: random.Random):
    if arm == "A":
        # Uniform random multipliers without replacement from [1, r - 1]
        seen = set()
        cs = []
        while len(cs) < J:
            c = rng.randrange(1, r)
            if c not in seen:
                seen.add(c)
                cs.append(c)
    elif arm == "B":
        # Dyadic geometric multipliers c_j = 2^j mod r
        cs = [pow(2, j, r) for j in range(J)]
    elif arm == "C":
        # Signed small-span multipliers {+-1, +-2, ..., +-(J/2)} mod r
        cs = []
        for s in range(1, J // 2 + 1):
            cs.append(s % r)
            cs.append((-s) % r)
    else:
        raise ValueError(arm)
    pts = [ec_mul_unreduced(c, P, a, p) for c in cs]
    return cs, pts


def run_cayley_brent_and_dlp(
    P, Q, a: int, p: int, r: int,
    cs, jump_pts, J_mask: int,
    a0: int, a1: int, salt: int, max_steps: int,
):
    """
    1. Run exact Brent cycle detection on f_C(X) = X + [c_{h(X)}]P starting from
       X_0 = [a0]P to obtain exact (mu, lambda, S = mu + lambda, capped).
    2. Record Walk 1's visited states X_0..X_{mu+lambda-1} (with exact P-scalars),
       then run a paired blind Walk 2 on the identical functional graph f_C starting
       from Y_0 = [a1]P + Q (tracking Y_t = [gamma_t]P + Q) up to min(max_steps, 4*(mu+lambda)+256)
       steps to detect either:
         - A cross-walk merge Y_j == X_i -> blind DLP recovery n_rec = (alpha_i - gamma_j) mod r
         - A self-cycle Y_j == Y_i -> disjoint / zero-difference (trivial) collision
         - Step cap exceeded
    """
    def step(X, coeff: int):
        if X is None:
            idx = splitmix64(salt) & J_mask
        else:
            idx = splitmix64(X[0] ^ salt) & J_mask
        return ec_add(X, jump_pts[idx], a, p), (coeff + cs[idx]) % r

    X0 = ec_mul_unreduced(a0, P, a, p)

    # Brent's algorithm for exact cycle length lam
    power = 1
    lam = 1
    tort = X0
    t_c = a0
    hare, h_c = step(X0, a0)
    steps_used = 1
    capped = False

    while tort != hare:
        if steps_used >= max_steps:
            capped = True
            break
        if power == lam:
            tort, t_c = hare, h_c
            power <<= 1
            lam = 0
        hare, h_c = step(hare, h_c)
        lam += 1
        steps_used += 1

    if capped:
        return max_steps, 0, max_steps, True, None, True, True

    # Find exact tail mu
    tort, t_c = X0, a0
    hare, h_c = X0, a0
    for _ in range(lam):
        hare, h_c = step(hare, h_c)
    mu = 0
    while tort != hare:
        tort, t_c = step(tort, t_c)
        hare, h_c = step(hare, h_c)
        mu += 1
        if mu > max_steps:
            return max_steps, lam, max_steps + lam, True, None, True, True

    # Build Walk 1 map X_i -> alpha_i for i = 0 .. mu + lam - 1 and verify X_{mu+lam} == X_mu
    walk1 = {}
    cur, cur_c = X0, a0
    for i in range(mu + lam):
        walk1[cur] = cur_c
        cur, cur_c = step(cur, cur_c)
    # Closure verification: cur == X_mu and (cur_c - walk1[X_mu]) % r == 0
    closure_ok = (cur in walk1) and ((cur_c - walk1[cur]) % r == 0)

    # Walk 2: blind Q-walk on identical functional graph f_C starting at Y_0 = [a1]P + Q
    Y = ec_add(ec_mul_unreduced(a1, P, a, p), Q, a, p)
    yc = a1
    seen2 = {}
    n_rec = None
    trivial_coll = False
    w2_cap = min(max_steps, 4 * (mu + lam) + 256)
    for _ in range(w2_cap):
        if Y in walk1:
            n_rec = (walk1[Y] - yc) % r
            break
        if Y in seen2:
            trivial_coll = True
            break
        seen2[Y] = yc
        Y, yc = step(Y, yc)
    else:
        trivial_coll = True

    return mu, lam, mu + lam, False, n_rec, trivial_coll, closure_ok


def bootstrap_ratio_ci(xs, ys, rng: random.Random, B: int = BOOT_RESAMPLES):
    """Paired bootstrap 95% CI for mean(xs) / mean(ys)."""
    n = len(xs)
    ratios = []
    for _ in range(B):
        sx = 0.0
        sy = 0.0
        for _ in range(n):
            idx = rng.randrange(n)
            sx += xs[idx]
            sy += ys[idx]
        ratios.append(sx / sy)
    ratios.sort()
    return round(ratios[int(0.025 * B)], 4), round(ratios[int(0.975 * B)], 4)


def bootstrap_mean_ci(xs, scale: float, rng: random.Random, B: int = BOOT_RESAMPLES):
    """Bootstrap 95% CI for mean(xs) / scale."""
    n = len(xs)
    vals = []
    for _ in range(B):
        s = 0.0
        for _ in range(n):
            s += xs[rng.randrange(n)]
        vals.append((s / n) / scale)
    vals.sort()
    return round(vals[int(0.025 * B)], 4), round(vals[int(0.975 * B)], 4)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    boot_rng = random.Random(SEED + 100003)
    violations = 0

    curves = [certify_prime_curve(k) for k in KS]

    print("T-9878: Cayley Jump-Set Structure in Teske r-Adding Pollard Rho (A=Uniform, B=2^j, C=Small-Span)")
    print("=" * 98)

    res = {
        "seed": SEED,
        "trials_per_cell": TRIALS,
        "boot_resamples": BOOT_RESAMPLES,
    }

    total_brent_runs = 0
    total_closures_ok = 0
    total_dlp_recovered = 0
    total_dlp_verified = 0
    total_capped = 0

    h1_pass_cells = 0
    h2_pass_cells = 0

    for k, (p, a, b, r, j_inv, P) in zip(KS, curves):
        norm = math.sqrt(math.pi * r / 2.0)
        max_steps = max(20000, int(12.0 * norm))
        res[f"k{k}_p"] = p
        res[f"k{k}_a"] = a
        res[f"k{k}_b"] = b
        res[f"k{k}_r"] = r
        res[f"k{k}_j"] = j_inv
        res[f"k{k}_Px"] = P[0]
        res[f"k{k}_Py"] = P[1]
        print(f"Certified k={k}: E/F_{p}: y^2=x^3+{a}x+{b}, r={r} ({r.bit_length()}b), j={j_inv}, sqrt(pi*r/2)={norm:.1f}")

        for J in JS:
            J_mask = J - 1
            arm_data = {arm: {"mu": [], "lam": [], "S": [], "triv": 0, "rec": 0, "cap": 0} for arm in ("A", "B", "C")}

            # Build Arm B and C jump tables once per (curve, J); Arm A is freshly sampled per trial
            cs_B, pts_B = build_jump_table("B", J, P, a, p, r, rng)
            cs_C, pts_C = build_jump_table("C", J, P, a, p, r, rng)

            for _ in range(TRIALS):
                n_sec = rng.randrange(1, r)
                Q = ec_mul_unreduced(n_sec, P, a, p)
                assert Q is not None
                a0 = rng.randrange(1, r)
                a1 = rng.randrange(1, r)
                salt = rng.randrange(1, 1 << 63)

                cs_A, pts_A = build_jump_table("A", J, P, a, p, r, rng)

                for arm, cs, pts in (("A", cs_A, pts_A), ("B", cs_B, pts_B), ("C", cs_C, pts_C)):
                    mu, lam, S, capped, n_rec, triv, clos_ok = run_cayley_brent_and_dlp(
                        P, Q, a, p, r, cs, pts, J_mask, a0, a1, salt, max_steps
                    )
                    total_brent_runs += 1
                    if clos_ok:
                        total_closures_ok += 1
                    else:
                        violations += 1
                    if capped:
                        arm_data[arm]["cap"] += 1
                        total_capped += 1
                    arm_data[arm]["mu"].append(mu)
                    arm_data[arm]["lam"].append(lam)
                    arm_data[arm]["S"].append(S)
                    if triv:
                        arm_data[arm]["triv"] += 1
                    if n_rec is not None:
                        total_dlp_recovered += 1
                        if n_rec == n_sec and ec_mul_unreduced(n_rec, P, a, p) == Q:
                            total_dlp_verified += 1
                            arm_data[arm]["rec"] += 1
                        else:
                            violations += 1

            mean_SA = sum(arm_data["A"]["S"]) / TRIALS
            mean_SB = sum(arm_data["B"]["S"]) / TRIALS
            mean_SC = sum(arm_data["C"]["S"]) / TRIALS
            mean_lamA = sum(arm_data["A"]["lam"]) / TRIALS
            mean_lamB = sum(arm_data["B"]["lam"]) / TRIALS
            mean_lamC = sum(arm_data["C"]["lam"]) / TRIALS
            med_SA = statistics.median(arm_data["A"]["S"])
            med_SB = statistics.median(arm_data["B"]["S"])
            med_SC = statistics.median(arm_data["C"]["S"])
            med_lamC = statistics.median(arm_data["C"]["lam"])

            ratio_BA = round(mean_SB / mean_SA, 4)
            ci_BA_lo, ci_BA_hi = bootstrap_ratio_ci(arm_data["B"]["S"], arm_data["A"]["S"], boot_rng)
            lamC_norm = round(mean_lamC / norm, 5)
            ci_lamC_lo, ci_lamC_hi = bootstrap_mean_ci(arm_data["C"]["lam"], norm, boot_rng)

            cell_h1 = (0.90 <= ratio_BA <= 1.10)
            cell_h2 = (lamC_norm < 0.25)
            if cell_h1:
                h1_pass_cells += 1
            if cell_h2:
                h2_pass_cells += 1

            prefix = f"k{k}_J{J}"
            res[f"{prefix}_A_mean_S_norm"] = round(mean_SA / norm, 4)
            res[f"{prefix}_A_med_S_norm"] = round(med_SA / norm, 4)
            res[f"{prefix}_A_mean_mu_norm"] = round((sum(arm_data["A"]["mu"]) / TRIALS) / norm, 4)
            res[f"{prefix}_A_mean_lam_norm"] = round(mean_lamA / norm, 4)
            res[f"{prefix}_A_triv_rate"] = round(arm_data["A"]["triv"] / TRIALS, 4)
            res[f"{prefix}_A_dlp_rec"] = arm_data["A"]["rec"]

            res[f"{prefix}_B_mean_S_norm"] = round(mean_SB / norm, 4)
            res[f"{prefix}_B_med_S_norm"] = round(med_SB / norm, 4)
            res[f"{prefix}_B_mean_mu_norm"] = round((sum(arm_data["B"]["mu"]) / TRIALS) / norm, 4)
            res[f"{prefix}_B_mean_lam_norm"] = round(mean_lamB / norm, 4)
            res[f"{prefix}_B_triv_rate"] = round(arm_data["B"]["triv"] / TRIALS, 4)
            res[f"{prefix}_B_dlp_rec"] = arm_data["B"]["rec"]

            res[f"{prefix}_C_mean_S_norm"] = round(mean_SC / norm, 5)
            res[f"{prefix}_C_med_S_norm"] = round(med_SC / norm, 5)
            res[f"{prefix}_C_mean_mu"] = round(sum(arm_data["C"]["mu"]) / TRIALS, 2)
            res[f"{prefix}_C_mean_lam"] = round(mean_lamC, 2)
            res[f"{prefix}_C_med_lam"] = round(med_lamC, 2)
            res[f"{prefix}_C_mean_lam_norm"] = lamC_norm
            res[f"{prefix}_C_lam_norm_ci_lo"] = ci_lamC_lo
            res[f"{prefix}_C_lam_norm_ci_hi"] = ci_lamC_hi
            res[f"{prefix}_C_triv_rate"] = round(arm_data["C"]["triv"] / TRIALS, 4)
            res[f"{prefix}_C_dlp_rec"] = arm_data["C"]["rec"]

            res[f"{prefix}_ratio_B_over_A"] = ratio_BA
            res[f"{prefix}_ratio_BA_ci_lo"] = ci_BA_lo
            res[f"{prefix}_ratio_BA_ci_hi"] = ci_BA_hi
            res[f"{prefix}_h1_pass"] = cell_h1
            res[f"{prefix}_h2_pass"] = cell_h2

            print(
                f"  k={k} J={J:2d}: S_A/N={mean_SA/norm:.3f}, S_B/N={mean_SB/norm:.3f}, "
                f"B/A={ratio_BA:.4f} [{ci_BA_lo:.4f},{ci_BA_hi:.4f}] (H1={'PASS' if cell_h1 else 'FAIL'}) | "
                f"lam_C={mean_lamC:5.1f} ({lamC_norm:.5f}*N, H2={'PASS' if cell_h2 else 'FAIL'}) | "
                f"DLP rec A/B/C={arm_data['A']['rec']}/{arm_data['B']['rec']}/{arm_data['C']['rec']}"
            )

    hypothesis_supported = (h1_pass_cells == 6 and h2_pass_cells == 6)
    res.update({
        "h1_pass_cells": h1_pass_cells,
        "h2_pass_cells": h2_pass_cells,
        "hypothesis_supported": hypothesis_supported,
        "verdict": "supports" if hypothesis_supported else "refutes",
        "total_brent_runs": total_brent_runs,
        "total_closures_ok": total_closures_ok,
        "total_capped": total_capped,
        "total_dlp_recovered": total_dlp_recovered,
        "total_dlp_verified": total_dlp_verified,
        "violations": violations,
        "ok": (
            violations == 0
            and total_closures_ok == total_brent_runs
            and total_dlp_verified == total_dlp_recovered
            and total_capped == 0
        ),
    })

    elapsed = time.perf_counter() - t0
    print(
        f"Summary: brent={total_closures_ok}/{total_brent_runs}, capped={total_capped}, "
        f"dlp_verified={total_dlp_verified}/{total_dlp_recovered}, "
        f"H1={h1_pass_cells}/6, H2={h2_pass_cells}/6 -> verdict={res['verdict']}, "
        f"violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9878_cayley_rho] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
