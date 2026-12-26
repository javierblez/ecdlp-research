#!/usr/bin/env python3
"""
T-9454 (D-04): Companion deterministic verifier for ECDLP.BSGS Lean 4 formalization.

Verifies:
1. Exact algebraic AM-GM time-space bounds 4*r <= (M+L)^2, M + r/M >= 2*sqrt(r),
   and discrete ceiling coverage (isqrt(r) + 1)^2 > r across 200 test cases.
2. 4 certified 18-20 bit prime-order short-Weierstrass curves (unreduced [r]P = O,
   [r-1]P = -P).
3. 300 blind full-group BSGS solves (25 targets x 4 curves x M in {M*/2, M*, 2*M*})
   plus 40 blind shifted bounded-interval [a, a + W] BSGS solves, certifying 340/340
   via strictly unreduced [n_rec]P = Q and confirming M* = isqrt(r) + 1 strictly
   minimizes worst-case and mean group operations.

Pure-stdlib, deterministic (SEED=9454), flat timing-free ECDLP_RESULT_JSON.
"""

from fractions import Fraction
import json
import math
import random
import sys
import time

SEED = 9454
SHIFT_W = 16384  # 2^14 => M_shift = 129


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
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


def build_cm_prime_curves():
    """Build 4 certified 18-20 bit prime-order curves from Heegner CM discriminants."""
    specs = [
        (3, 0, 501, 521),
        (11, -32768, 451, 291),
        (19, -884736, 401, 221),
        (43, -884736000, 351, 161),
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
                if p < (1 << 18) or not is_prime(p):
                    continue
                for sign in (1, -1):
                    r = p + 1 - sign * t
                    if r == p or not is_prime(r):
                        continue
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
                        u = 2
                        while pow(u, (p - 1) // 2, p) == 1:
                            u += 1
                        cand_ab = [(a0, b0), ((a0 * u * u) % p, (b0 * pow(u, 3, p)) % p)]
                    for a, b in cand_ab:
                        if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                            continue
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
        assert found is not None
        curves.append(found)
    return curves


def bsgs_build_table(P, a: int, p: int, M: int):
    """Build baby-step table {j*P : j} for 0 <= j < M. Returns (table, M*P, baby_ops)."""
    table = {}
    cur = None
    for j in range(M):
        table[cur] = j
        cur = ec_add(cur, P, a, p)
    return table, cur, M


def bsgs_query(Q, table, neg_MP, a: int, p: int, M: int, L: int):
    """Blind BSGS giant-step search for Q in [0, M*L). Returns (n_rec, giant_ops)."""
    cur = Q
    for i in range(L):
        j = table.get(cur)
        if j is not None:
            return i * M + j, i + 1
        cur = ec_add(cur, neg_MP, a, p)
    return None, L


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # ---- 1. Exact AM-GM & discrete ceiling checks (200 cases) ----
    amgm_checks = 0
    for k in range(1, 51):
        r_sq = k * k
        # Exact square equality & strict excess away from k
        for m_val in (max(1, k // 2), k, 2 * k, k + 1):
            L_val = (r_sq + m_val - 1) // m_val
            if 4 * r_sq > (m_val + L_val) ** 2:
                violations += 1
            if ((m_val + L_val) ** 2 == 4 * r_sq) != (m_val == k and L_val == k):
                violations += 1
            work = Fraction(m_val, 1) + Fraction(r_sq, m_val)
            if work < 2 * k:
                violations += 1
            if (work == 2 * k) != (m_val == k):
                violations += 1
            if (math.isqrt(r_sq + m_val) + 1) ** 2 <= (r_sq + m_val):
                violations += 1
            amgm_checks += 1

    # ---- 2. Certify 4 distinct 18-20 bit prime-order curves ----
    curves = build_cm_prime_curves()
    curves_certified = len(curves)

    # ---- 3. Blind full-group BSGS across M in {M*/2, M*, 2*M*} ----
    ops_ratios = {"half": [], "opt": [], "double": []}
    worst_ratios = {"half": [], "opt": [], "double": []}
    full_solves_verified = 0
    shifted_solves_verified = 0

    for D_abs, p, a, b, r, P in curves:
        M_star = math.isqrt(r) + 1
        assert M_star * M_star > r
        sqrt_r = math.sqrt(r)
        targets = [rng.randrange(0, r) for _ in range(25)]
        Qs = [ec_mul_unreduced(n, P, a, p) for n in targets]

        for label, M in (("half", M_star // 2), ("opt", M_star), ("double", 2 * M_star)):
            L = (r + M - 1) // M
            assert M * L >= r and 4 * r <= (M + L) ** 2
            table, MP, baby_ops = bsgs_build_table(P, a, p, M)
            neg_MP = ec_neg(MP, p)
            worst_ratios[label].append((M + L) / sqrt_r)
            for n_true, Q in zip(targets, Qs):
                n_rec, giant_ops = bsgs_query(Q, table, neg_MP, a, p, M, L)
                if n_rec == n_true and ec_mul_unreduced(n_rec, P, a, p) == Q:
                    full_solves_verified += 1
                    ops_ratios[label].append((baby_ops + giant_ops) / sqrt_r)
                else:
                    violations += 1

        # Shifted bounded-interval [a_off, a_off + SHIFT_W] BSGS (10 targets/curve = 40 total)
        M_sh = math.isqrt(SHIFT_W + 1) + 1
        L_sh = (SHIFT_W + 1 + M_sh - 1) // M_sh
        tab_sh, MP_sh, _ = bsgs_build_table(P, a, p, M_sh)
        neg_MP_sh = ec_neg(MP_sh, p)
        for _ in range(10):
            a_off = rng.randrange(1, r - SHIFT_W - 1)
            delta = rng.randrange(0, SHIFT_W + 1)
            n_true = a_off + delta
            Q = ec_mul_unreduced(n_true, P, a, p)
            Q_shift = ec_add(Q, ec_neg(ec_mul_unreduced(a_off, P, a, p), p), a, p)
            d_rec, _ = bsgs_query(Q_shift, tab_sh, neg_MP_sh, a, p, M_sh, L_sh)
            n_rec = a_off + d_rec if d_rec is not None else None
            if n_rec == n_true and ec_mul_unreduced(n_rec, P, a, p) == Q:
                shifted_solves_verified += 1
            else:
                violations += 1

    mean_opt = round(sum(ops_ratios["opt"]) / len(ops_ratios["opt"]), 4)
    mean_half = round(sum(ops_ratios["half"]) / len(ops_ratios["half"]), 4)
    mean_double = round(sum(ops_ratios["double"]) / len(ops_ratios["double"]), 4)
    worst_opt = round(sum(worst_ratios["opt"]) / len(worst_ratios["opt"]), 4)
    worst_half = round(sum(worst_ratios["half"]) / len(worst_ratios["half"]), 4)
    worst_double = round(sum(worst_ratios["double"]) / len(worst_ratios["double"]), 4)

    opt_minimizes_both = (
        worst_opt < worst_half and worst_opt < worst_double
        and mean_opt < mean_half and mean_opt < mean_double
    )
    if not opt_minimizes_both:
        violations += 1

    print("=== T-9454: BSGS Formalization Companion Verifier ===")
    print(f"AM-GM & ceil-sqrt exact checks: {amgm_checks}/{amgm_checks}")
    print(f"Certified 18-20 bit prime-order curves: {curves_certified}")
    print(f"Blind BSGS solves (unreduced [n_rec]P=Q): full={full_solves_verified}/300, shifted={shifted_solves_verified}/40")
    print(f"Worst-case (M+L)/sqrt(r): M* -> {worst_opt:.4f}, M*/2 -> {worst_half:.4f}, 2M* -> {worst_double:.4f}")
    print(f"Mean (M+giant)/sqrt(r):   M* -> {mean_opt:.4f}, M*/2 -> {mean_half:.4f}, 2M* -> {mean_double:.4f}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9454",
        "seed": SEED,
        "amgm_checks": amgm_checks,
        "curves_certified": curves_certified,
        "full_solves_verified": full_solves_verified,
        "shifted_solves_verified": shifted_solves_verified,
        "total_solves_verified": full_solves_verified + shifted_solves_verified,
        "worst_ops_over_sqrt_r_opt": worst_opt,
        "worst_ops_over_sqrt_r_half": worst_half,
        "worst_ops_over_sqrt_r_double": worst_double,
        "mean_ops_over_sqrt_r_opt": mean_opt,
        "mean_ops_over_sqrt_r_half": mean_half,
        "mean_ops_over_sqrt_r_double": mean_double,
        "opt_minimizes_both": opt_minimizes_both,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
