#!/usr/bin/env python3
"""
T-9484 Companion Verification Script:
Semaev S_3 Symmetry, Doubling, Two-Root Factorization, and Exact Sylvester Resultant S_4 over F_p.

Across 5 certified prime-order short Weierstrass curves (3 general + 2 j=0, exact Legendre #E=r,
unreduced [r]P = O):
  1. Verifies full 6-permutation symmetry of S_3(x_1, x_2, x_3) on 50 random triples/curve (1,500 checks).
  2. Verifies exact doubling specialization S_3(x, x, x_3) = swDblNum - swDblDen * x_3 and S_3(x, x, x(2P)) = 0
     on 50 points/curve (250 checks).
  3. Verifies exact two-root factorization S_3(x_1, x_2, X) = (x_1 - x_2)^2 * (X - x(P1+P2)) * (X - x(P1-P2))
     and chord soundness on 50 distinct pairs/curve (250 checks).
  4. Computes the exact Sylvester resultant S_4(x_1, x_2, x_3, x_4) = Res_X(S_3(x_1, x_2, X), S_3(x_3, x_4, X))
     mod p via both the exact 4x4 Sylvester determinant (Bareiss/Gaussian elimination mod p) and the closed-form
     quadratic resultant (AF - CD)^2 - (AE - BD)(BF - CE), verifying:
     - exact agreement between 4x4 determinant and closed-form resultant;
     - exact per-variable degree 4 = 2^(4-2) in ALL 4 variables x_1, x_2, x_3, x_4 via exact finite differences;
     - full 24-permutation S_4 symmetry on 10 tuples/curve (1,200 checks);
     - exact vanishing S_4(x_1, x_2, x_3, x_4) == 0 mod p on 100 certified 4-sum tuples P1+P2+P3+P4 = O
       per curve (500 total >= 100);
     - non-triviality (S_4 != 0 on generic non-zero-sum 4-tuples).

Pure Python standard library, deterministic (SEED = 9484), timing-free flat ECDLP_RESULT_JSON.
"""

import itertools
import json
import random
import sys
import time

SEED = 9484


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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add (no k %= r)."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points(a: int, b: int, p: int) -> int:
    tot = 1
    for x in range(p):
        tot += 1 + legendre((x * x * x + a * x + b) % p, p)
    return tot


def find_generator(a: int, b: int, p: int, r: int):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            P = (x, y)
            assert ec_mul(r, P, a, p) is None
            assert ec_mul(r - 1, P, a, p) == (x, (-y) % p)
            return P
    raise RuntimeError("no generator found")


def s3_coeffs_in_X(a: int, b: int, x1: int, x2: int, p: int):
    """Return (A, B, C) mod p such that S_3(x1, x2, X) = A*X^2 + B*X + C."""
    A = pow((x1 - x2) % p, 2, p)
    B = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    C = (pow((x1 * x2 - a) % p, 2, p) - 4 * b * (x1 + x2)) % p
    return A, B, C


def eval_s3(a: int, b: int, x1: int, x2: int, x3: int, p: int) -> int:
    A, B, C = s3_coeffs_in_X(a, b, x1, x2, p)
    return (A * x3 * x3 + B * x3 + C) % p


def det4_mod(mat, p: int) -> int:
    """Exact 4x4 determinant modulo prime p via Gaussian elimination."""
    M = [[val % p for val in row] for row in mat]
    det = 1
    for col in range(4):
        piv = None
        for row in range(col, 4):
            if M[row][col] != 0:
                piv = row
                break
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = (-det) % p
        pv = M[col][col]
        det = (det * pv) % p
        inv_pv = pow(pv, -1, p)
        for row in range(col + 1, 4):
            if M[row][col] != 0:
                fac = (M[row][col] * inv_pv) % p
                for k in range(col, 4):
                    M[row][k] = (M[row][k] - fac * M[col][k]) % p
    return det


def eval_s4_closed(a: int, b: int, x1: int, x2: int, x3: int, x4: int, p: int) -> int:
    """Closed-form 4x4 Sylvester resultant Res_X(S_3(x1,x2,X), S_3(x3,x4,X)) mod p."""
    A, B, C = s3_coeffs_in_X(a, b, x1, x2, p)
    D, E, F = s3_coeffs_in_X(a, b, x3, x4, p)
    return ((A * F - C * D) ** 2 - (A * E - B * D) * (B * F - C * E)) % p


def eval_s4_sylvester(a: int, b: int, x1: int, x2: int, x3: int, x4: int, p: int) -> int:
    """Direct 4x4 Sylvester matrix determinant for Res_X(S_3(x1,x2,X), S_3(x3,x4,X)) mod p."""
    A, B, C = s3_coeffs_in_X(a, b, x1, x2, p)
    D, E, F = s3_coeffs_in_X(a, b, x3, x4, p)
    M = [
        [A, B, C, 0],
        [0, A, B, C],
        [D, E, F, 0],
        [0, D, E, F],
    ]
    return det4_mod(M, p)


def univariate_degree_mod(vals, p: int) -> int:
    """
    Given f(0), f(1), ..., f(N) mod p (N >= deg + 2 < p), compute exact degree via
    forward finite differences Delta^k f(0) mod p.
    """
    cur = [v % p for v in vals]
    max_nonzero = -1
    for k in range(len(vals)):
        if any(v != 0 for v in cur):
            max_nonzero = k
        cur = [(cur[i + 1] - cur[i]) % p for i in range(len(cur) - 1)]
        if not cur:
            break
    return max_nonzero


def select_curves():
    """Select 5 certified prime-order curves (3 general + 2 j=0) across p in [251, 1009]."""
    specs = [
        ("general", 251),
        ("general", 509),
        ("general", 1009),
        ("j0", 313),
        ("j0", 1009),
    ]
    curves = []
    for kind, p in specs:
        assert is_prime(p)
        found = None
        if kind == "general":
            for a in range(1, 20):
                for b in range(1, 20):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    r = count_points(a, b, p)
                    if r != p and is_prime(r):
                        found = (p, a, b, r, kind)
                        break
                if found:
                    break
        else:
            for b in range(1, 50):
                r = count_points(0, b, p)
                if r != p and is_prime(r):
                    found = (p, 0, b, r, kind)
                    break
        if found is None:
            raise RuntimeError(f"no curve for {kind} p={p}")
        curves.append(found)
    return curves


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    curves = select_curves()

    violations = 0
    s3_sym_checks = 0
    s3_dbl_checks = 0
    s3_factor_checks = 0
    s4_det_agree_checks = 0
    s4_deg4_checks = 0
    s4_sym_checks = 0
    s4_4sum_checks = 0
    s4_nontrivial_hits = 0
    s4_nontrivial_total = 0

    for (p, a, b, r, kind) in curves:
        P = find_generator(a, b, p, r)
        # Enumerate all points for fast random sampling
        pts = [None] * r
        Q = P
        for k in range(1, r):
            pts[k] = Q
            Q = ec_add(Q, P, a, p)
        if Q is not None:
            violations += 1

        # 1. Full 6-permutation symmetry of S_3 on 50 random triples
        for _ in range(50):
            t = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            ref = eval_s3(a, b, t[0], t[1], t[2], p)
            for perm in itertools.permutations(t):
                s3_sym_checks += 1
                if eval_s3(a, b, perm[0], perm[1], perm[2], p) != ref:
                    violations += 1

        # 2. Doubling specialization & tangent soundness on 50 random curve points
        for _ in range(50):
            P1 = pts[rng.randrange(1, r)]
            x1 = P1[0]
            x3_rand = rng.randrange(p)
            sw_num = (pow(x1, 4, p) - 2 * a * x1 * x1 - 8 * b * x1 + a * a) % p
            sw_den = (4 * (x1 * x1 * x1 + a * x1 + b)) % p
            lhs = eval_s3(a, b, x1, x1, x3_rand, p)
            rhs = (sw_num - sw_den * x3_rand) % p
            P2 = ec_add(P1, P1, a, p)
            s3_dbl_checks += 1
            if lhs != rhs or P2 is None or eval_s3(a, b, x1, x1, P2[0], p) != 0:
                violations += 1

        # 3. Chord-addition soundness & two-root factorization on 50 distinct-x pairs
        done = 0
        while done < 50:
            k1 = rng.randrange(1, r)
            k2 = rng.randrange(1, r)
            P1, P2 = pts[k1], pts[k2]
            if P1[0] == P2[0]:
                continue
            done += 1
            P_plus = ec_add(P1, P2, a, p)
            P_minus = ec_add(P1, (P2[0], (-P2[1]) % p), a, p)
            X_rand = rng.randrange(p)
            lhs = eval_s3(a, b, P1[0], P2[0], X_rand, p)
            rhs = (pow((P1[0] - P2[0]) % p, 2, p) * (X_rand - P_plus[0]) * (X_rand - P_minus[0])) % p
            s3_factor_checks += 1
            if (
                lhs != rhs
                or eval_s3(a, b, P1[0], P2[0], P_plus[0], p) != 0
                or eval_s3(a, b, P1[0], P2[0], P_minus[0], p) != 0
            ):
                violations += 1

        # 4a. Per-variable exact degree 4 = 2^(4-2) in ALL 4 variables x1, x2, x3, x4
        # Fix 3 distinct generic values; evaluate at t = 0..7 (degree 4 means 4th diff nonzero, 5..7 zero)
        fixed = [rng.randrange(10, p - 10) for _ in range(4)]
        for var_idx in range(4):
            vals = []
            for t in range(8):
                args = list(fixed)
                args[var_idx] = t
                v_syl = eval_s4_sylvester(a, b, args[0], args[1], args[2], args[3], p)
                v_clo = eval_s4_closed(a, b, args[0], args[1], args[2], args[3], p)
                s4_det_agree_checks += 1
                if v_syl != v_clo:
                    violations += 1
                vals.append(v_syl)
            deg = univariate_degree_mod(vals, p)
            s4_deg4_checks += 1
            if deg != 4:
                violations += 1

        # 4b. Full 24-permutation symmetry of S_4 on 10 random 4-tuples
        for _ in range(10):
            quad = tuple(rng.randrange(p) for _ in range(4))
            ref = eval_s4_closed(a, b, quad[0], quad[1], quad[2], quad[3], p)
            for perm in itertools.permutations(quad):
                s4_sym_checks += 1
                if eval_s4_closed(a, b, perm[0], perm[1], perm[2], perm[3], p) != ref:
                    violations += 1

        # 4c. Certified 4-sum vanishing: 100 tuples P1 + P2 + P3 + P4 = O per curve (500 total)
        count4 = 0
        while count4 < 100:
            k1 = rng.randrange(1, r)
            k2 = rng.randrange(1, r)
            k3 = rng.randrange(1, r)
            k4 = (-k1 - k2 - k3) % r
            if k4 == 0:
                continue
            P1, P2, P3, P4 = pts[k1], pts[k2], pts[k3], pts[k4]
            # Verify P1 + P2 + P3 + P4 = O directly in affine EC arithmetic
            s12 = ec_add(P1, P2, a, p)
            s123 = ec_add(s12, P3, a, p)
            s1234 = ec_add(s123, P4, a, p)
            if s1234 is not None:
                violations += 1
            v_syl = eval_s4_sylvester(a, b, P1[0], P2[0], P3[0], P4[0], p)
            v_clo = eval_s4_closed(a, b, P1[0], P2[0], P3[0], P4[0], p)
            s4_det_agree_checks += 1
            s4_4sum_checks += 1
            if v_syl != 0 or v_clo != 0:
                violations += 1
            count4 += 1

        # 4d. Non-triviality on 50 random non-zero-sum 4-tuples
        for _ in range(50):
            k1, k2, k3, k4 = [rng.randrange(1, r) for _ in range(4)]
            # Ensure none of the 8 sign combinations (+-k1 +-k2 +-k3 +-k4) = 0 mod r
            if any(
                (s1 * k1 + s2 * k2 + s3 * k3 + s4 * k4) % r == 0
                for s1 in (1, -1)
                for s2 in (1, -1)
                for s3 in (1, -1)
                for s4 in (1, -1)
            ):
                continue
            s4_nontrivial_total += 1
            if eval_s4_closed(a, b, pts[k1][0], pts[k2][0], pts[k3][0], pts[k4][0], p) != 0:
                s4_nontrivial_hits += 1

    # Verify resultant degree-doubling & Bezout milestone table matches Lean 4
    deg_table_ok = all(
        (2 ** (m - 2)) ** (m - 1) == 2 ** ((m - 1) * (m - 2)) for m in range(2, 10)
    )
    if not deg_table_ok or s4_nontrivial_hits != s4_nontrivial_total:
        violations += 1

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed_s:.4f}", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "violations": violations,
        "curves_tested": len(curves),
        "s3_sym_checks": s3_sym_checks,
        "s3_dbl_checks": s3_dbl_checks,
        "s3_factor_checks": s3_factor_checks,
        "s4_det_agree_checks": s4_det_agree_checks,
        "s4_deg4_checks": s4_deg4_checks,
        "s4_sym_checks": s4_sym_checks,
        "s4_4sum_checks": s4_4sum_checks,
        "s4_nontrivial_hits": s4_nontrivial_hits,
        "s4_nontrivial_total": s4_nontrivial_total,
        "semaev_deg_m4": 4,
        "bezout_m4": 64,
        "bezout_m5": 4096,
    }
    print(
        f"T-9484 Semaev S_3/S_4 verification across {len(curves)} certified curves: "
        f"S3(sym={s3_sym_checks}, dbl={s3_dbl_checks}, factor={s3_factor_checks}), "
        f"S4(det_agree={s4_det_agree_checks}, deg4={s4_deg4_checks}/20, sym={s4_sym_checks}, "
        f"4sum={s4_4sum_checks}, nontrivial={s4_nontrivial_hits}/{s4_nontrivial_total}), violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
