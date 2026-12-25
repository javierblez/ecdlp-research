#!/usr/bin/env python3
"""
T-9441 (D-04): Companion deterministic verifier for ECDLP.Kangaroo Lean 4 formalization.

Verifies:
1. Exact AM-GM polynomial & real step-mean optimality bounds W/(2m) + 2m >= 2*sqrt(W)
   and exact +25% suboptimality (5/2 vs 2) at m*/2 and 2*m* across 200 (W, m) pairs.
2. Certified prime-order elliptic curves over F_p (32-bit CM primes via Cornacchia,
   unreduced [r]P = O and [r-1]P = -P).
3. Explicit tame-wild distinguished-point Pollard-kangaroo ECDLP solves over [0, W]
   (W = 65536, m* = 128) at m in {64, 128, 256}, plus shifted-interval [a, a+W] solves
   and negation-map extraction checks, all certified via strictly unreduced [n_rec]P = Q.

Pure-stdlib, deterministic (SEED=9441), flat timing-free ECDLP_RESULT_JSON.
"""

from fractions import Fraction
import json
import math
import random
import sys
import time

SEED = 9441
W = 65536          # 2^16 => sqrt(W) = 256, optimal m* = 128
SQRT_W = 256
M_OPT = 128
DP_BITS = 5        # 1/32 DP density (overhead ~32 steps << 512)
DP_MASK = (1 << DP_BITS) - 1


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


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
    """Strictly unreduced double-and-add scalar multiplication (never k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def build_cm_curves():
    """
    Construct 4 distinct certified 32-bit prime-order curves from Heegner CM
    discriminants D in {-3, -11, -19, -43} via 4p = t^2 + |D| y^2 with prime r = p + 1 - t.
    """
    specs = [
        # (|D|, j_inv_int, start_t, start_y)
        (3, 0, 50001, 52001),
        (11, -32768, 45001, 27001),
        (19, -884736, 40001, 20001),
        (43, -884736000, 35001, 13001),
    ]
    curves = []
    for D_abs, j_int, t0, y0 in specs:
        found = None
        for dy in range(0, 400, 2):
            y = y0 + dy
            for dt in range(0, 400, 2):
                t = t0 + dt
                num = t * t + D_abs * y * y
                if num % 4 != 0:
                    continue
                p = num // 4
                if p.bit_length() < 31 or not is_probable_prime(p):
                    continue
                for sign in (1, -1):
                    r = p + 1 - sign * t
                    if r == p or not is_probable_prime(r):
                        continue
                    # Build Weierstrass coefficients (a, b) with j-invariant j_int mod p
                    if j_int == 0:
                        cand_ab = [(0, b) for b in range(1, 25)]
                    else:
                        jm = j_int % p
                        den = (1728 - jm) % p
                        if den == 0:
                            continue
                        k = (jm * pow(den, -1, p)) % p
                        a0 = (3 * k) % p
                        b0 = (2 * k) % p
                        # Check both quadratic twists
                        u = 2
                        while pow(u, (p - 1) // 2, p) == 1:
                            u += 1
                        cand_ab = [(a0, b0), ((a0 * u * u) % p, (b0 * pow(u, 3, p)) % p)]
                    for a, b in cand_ab:
                        if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                            continue
                        # Find a point and certify unreduced [r]P == O and [r-1]P == -P
                        for x in range(1, 200):
                            yy = mod_sqrt((x * x * x + a * x + b) % p, p)
                            if yy is None or yy == 0:
                                continue
                            P = (x, yy)
                            if ec_mul_unreduced(r, P, a, p) is None:
                                assert ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p)
                                found = (D_abs, p, a, b, r, P)
                                break
                        if found:
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        assert found is not None, f"Failed to construct CM curve for D=-{D_abs}"
        curves.append(found)
    return curves


def make_step_table(mean_step: int, P, a: int, p: int):
    """
    Build a 16-entry deterministic step table with exact mean equal to mean_step
    and gcd(steps) == 1 (coprime spread across [1, 2*mean_step - 1] to prevent
    modular-residue trapping).
    """
    assert mean_step >= 16
    # Deterministic coprime offsets symmetric around mean_step with odd/even mix
    # Pair (mean_step - d_i, mean_step + d_i) preserves exact mean; odd offsets ensure gcd == 1.
    deltas = [1, 3, 7, 13, 21, 31, 43, 57]
    scale = max(1, (mean_step - 4) // 57)
    base = []
    for idx, d in enumerate(deltas):
        off = min(mean_step - 1, d * scale + (idx % 2))
        base.append(mean_step - off)
        base.append(mean_step + off)
    base.sort()
    assert sum(base) == 16 * mean_step
    assert math.gcd(*base) == 1
    pts = [ec_mul_unreduced(s, P, a, p) for s in base]
    return base, pts


def kangaroo_solve_dp(P, Q, a: int, p: int, r: int, W_bound: int, steps, step_pts):
    """
    Interleaved tame-wild distinguished-point Pollard kangaroo for Q = n*P, n in [0, W_bound].
    Tame starts at (W_bound // 2) * P; wild starts at Q.
    Returns (n_rec, d_T, d_W, ops).
    """
    tame_d = W_bound // 2
    tame_P = ec_mul_unreduced(tame_d, P, a, p)
    wild_d = 0
    wild_P = Q

    dp_tame = {}
    dp_wild = {}
    ops = 0

    # Check initial points
    if tame_P is not None and (tame_P[0] & DP_MASK) == 0:
        dp_tame[tame_P] = tame_d
    if wild_P is not None and (wild_P[0] & DP_MASK) == 0:
        if wild_P in dp_tame:
            dT = dp_tame[wild_P]
            return ((dT - wild_d) % r), dT, wild_d, ops
        dp_wild[wild_P] = wild_d

    max_ops = 40 * SQRT_W
    while ops < max_ops:
        # One tame step
        h_t = (tame_P[0] * 0x9E3779B1 + 17) & 15 if tame_P is not None else 0
        tame_P = ec_add(tame_P, step_pts[h_t], a, p)
        tame_d += steps[h_t]
        ops += 1
        if tame_P is not None and (tame_P[0] & DP_MASK) == 0:
            if tame_P in dp_wild:
                dW = dp_wild[tame_P]
                return ((tame_d - dW) % r), tame_d, dW, ops
            if tame_P not in dp_tame:
                dp_tame[tame_P] = tame_d

        # One wild step
        h_w = (wild_P[0] * 0x9E3779B1 + 17) & 15 if wild_P is not None else 0
        wild_P = ec_add(wild_P, step_pts[h_w], a, p)
        wild_d += steps[h_w]
        ops += 1
        if wild_P is not None and (wild_P[0] & DP_MASK) == 0:
            if wild_P in dp_tame:
                dT = dp_tame[wild_P]
                return ((dT - wild_d) % r), dT, wild_d, ops
            if wild_P not in dp_wild:
                dp_wild[wild_P] = wild_d

    raise RuntimeError("kangaroo did not collide within cap")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # ---- 1. Exact AM-GM & +25% suboptimality algebraic verification ----
    amgm_checks = 0
    subopt_exact_checks = 0
    for k in range(1, 51):
        W_val = 4 * k * k
        m_star = k  # sqrt(W_val) / 2 = k
        for m_val in (max(1, k // 2), k, 2 * k, k + 1):
            lhs = (W_val + 4 * m_val * m_val) ** 2
            rhs = 16 * m_val * m_val * W_val
            diff = lhs - rhs
            if diff != (W_val - 4 * m_val * m_val) ** 2 or diff < 0:
                violations += 1
            if (diff == 0) != (4 * m_val * m_val == W_val):
                violations += 1
            work = Fraction(W_val, 2 * m_val) + Fraction(2 * m_val, 1)
            opt_work = Fraction(2 * (2 * k), 1)  # 2 * sqrt(W_val) = 4k
            if work < opt_work:
                violations += 1
            if (work == opt_work) != (m_val == m_star):
                violations += 1
            amgm_checks += 1
        # Exact +25% suboptimality at m*/2 and 2*m* using exact Fractions
        w_half = Fraction(W_val, 2 * Fraction(m_star, 2)) + 2 * Fraction(m_star, 2)
        w_dbl = Fraction(W_val, 2 * (2 * m_star)) + 2 * (2 * m_star)
        expected_subopt = Fraction(5, 2) * (2 * k)  # (5/2) * sqrt(W_val) = 5k
        if w_half != expected_subopt or w_dbl != expected_subopt:
            violations += 1
        subopt_exact_checks += 1

    # ---- 2. Certify 4 distinct 32-bit prime-order curves ----
    curves = build_cm_curves()
    curves_certified = len(curves)
    for D_abs, p, a, b, r, P in curves:
        if not ec_on_curve(P, a, b, p):
            violations += 1
        if ec_mul_unreduced(r, P, a, p) is not None or ec_mul_unreduced(r - 1, P, a, p) != ec_neg(P, p):
            violations += 1

    # ---- 3. Tame-wild DP kangaroo benchmark across m in {64, 128, 256} ----
    ops_by_m = {64: [], 128: [], 256: []}
    trials_per_curve = {128: 20, 64: 10, 256: 10}
    total_solves = 0
    exact_int_nowrap_matches = 0
    unreduced_ec_checks = 0

    for D_abs, p, a, b, r, P in curves:
        for m_val in (128, 64, 256):
            steps, step_pts = make_step_table(m_val, P, a, p)
            for _ in range(trials_per_curve[m_val]):
                n_true = rng.randrange(0, W + 1)
                Q = ec_mul_unreduced(n_true, P, a, p)
                n_rec, dT, dW, ops = kangaroo_solve_dp(P, Q, a, p, r, W, steps, step_pts)
                total_solves += 1
                ops_by_m[m_val].append(ops)
                # Verify exact unreduced [n_rec]P == Q and n_rec == n_true
                if n_rec == n_true and ec_mul_unreduced(n_rec, P, a, p) == Q:
                    unreduced_ec_checks += 1
                else:
                    violations += 1
                # Verify exact no-wrap integer recovery theorem (|dT - dW - n| < r => dT - dW == n)
                if abs(dT - dW - n_true) < r and (dT - dW) == n_true:
                    exact_int_nowrap_matches += 1
                else:
                    violations += 1

    # ---- 4. Shifted-interval [a_off, a_off + W] recovery & negation-map checks (20 each) ----
    shifted_checks_passed = 0
    negation_checks_passed = 0
    for D_abs, p, a, b, r, P in curves:
        steps, step_pts = make_step_table(M_OPT, P, a, p)
        for _ in range(5):
            a_off = rng.randrange(1, r - W - 1)
            delta = rng.randrange(0, W + 1)
            n_true = a_off + delta
            Q = ec_mul_unreduced(n_true, P, a, p)
            Q_shift = ec_add(Q, ec_neg(ec_mul_unreduced(a_off, P, a, p), p), a, p)
            d_rec, dT, dW, _ = kangaroo_solve_dp(P, Q_shift, a, p, r, W, steps, step_pts)
            n_rec = a_off + d_rec
            if n_rec == n_true and ec_mul_unreduced(n_rec, P, a, p) == Q:
                shifted_checks_passed += 1
            else:
                violations += 1

            # Negation-map collision theorem check: dT_neg * P == -(Q + dW_neg * P) => -(dT+dW) = n mod r
            dW_neg = rng.randrange(1, 5000)
            dT_neg = (-(n_true + dW_neg)) % r
            lhs_pt = ec_mul_unreduced(dT_neg, P, a, p)
            rhs_pt = ec_neg(ec_add(Q, ec_mul_unreduced(dW_neg, P, a, p), a, p), p)
            if lhs_pt == rhs_pt and ((-(dT_neg + dW_neg)) % r) == n_true:
                negation_checks_passed += 1
            else:
                violations += 1

    mean_ratio_opt = round(sum(ops_by_m[128]) / (len(ops_by_m[128]) * SQRT_W), 4)
    mean_ratio_half = round(sum(ops_by_m[64]) / (len(ops_by_m[64]) * SQRT_W), 4)
    mean_ratio_double = round(sum(ops_by_m[256]) / (len(ops_by_m[256]) * SQRT_W), 4)
    opt_beats_subopt = (mean_ratio_opt < mean_ratio_half) and (mean_ratio_opt < mean_ratio_double)
    if not opt_beats_subopt:
        violations += 1

    print("=== T-9441: Pollard-Kangaroo Formalization Companion Verifier ===")
    print(f"AM-GM exact checks: {amgm_checks}/{amgm_checks}, +25% suboptimality checks: {subopt_exact_checks}/{subopt_exact_checks}")
    print(f"Certified 32-bit CM prime-order curves: {curves_certified}")
    print(f"Kangaroo solves: {unreduced_ec_checks}/{total_solves} unreduced [n_rec]P=Q, {exact_int_nowrap_matches}/{total_solves} exact no-wrap Int")
    print(f"Shifted-interval [a,a+W] solves: {shifted_checks_passed}/20, negation-map checks: {negation_checks_passed}/20")
    print(f"Mean ops/sqrt(W): m*=128 -> {mean_ratio_opt:.4f}, m*/2=64 -> {mean_ratio_half:.4f}, 2m*=256 -> {mean_ratio_double:.4f}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9441",
        "seed": SEED,
        "W": W,
        "m_opt": M_OPT,
        "amgm_checks": amgm_checks,
        "subopt_exact_checks": subopt_exact_checks,
        "curves_certified": curves_certified,
        "total_solves": total_solves,
        "unreduced_ec_checks": unreduced_ec_checks,
        "exact_int_nowrap_matches": exact_int_nowrap_matches,
        "shifted_checks_passed": shifted_checks_passed,
        "negation_checks_passed": negation_checks_passed,
        "mean_ops_over_sqrtW_opt": mean_ratio_opt,
        "mean_ops_over_sqrtW_half": mean_ratio_half,
        "mean_ops_over_sqrtW_double": mean_ratio_double,
        "opt_beats_subopt": opt_beats_subopt,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
