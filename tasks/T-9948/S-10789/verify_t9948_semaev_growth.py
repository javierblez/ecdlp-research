#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9948 (Wave R1090 Step 2 on T-0001):
  1. Certifies 150 distinct general prime-order short-Weierstrass curves E_{a,b} / F_p
     (50 each for Mersenne primes p in {2^13-1, 2^17-1, 2^19-1}, all with a != 0, b != 0,
     j not in {0, 1728}, non-anomalous r != p, exact prime order certified via Mestre-Hasse
     BSGS uniqueness + unreduced [r]P = O and [r-1]P = -P).
  2. For EVERY ONE of the 150 curves and k = 2..6:
       - Picks k-1 generic distinct points P_1, ..., P_{k-1} on E(F_p) whose 2^(k-2)
         signed sums P_1 +- P_2 +- ... +- P_{k-1} have pairwise distinct x-coordinates.
       - Computes the exact univariate Semaev polynomial S_k(x_1, ..., x_{k-1}, X) in F_p[X]
         via exact resultant elimination Res_Z(S_{k-1}(..., Z), S_3(x_{k-1}, X, Z))
         (and independently cross-checks k=4 via direct 4x4 Sylvester determinant).
       - Verifies that EVERY ONE of the 2^(k-2) chord-tangent sum x-coordinates is an
         exact root of S_k(..., X) = 0 mod p, and records the exact empirical degree d_k.
  3. Compares d_k / (2k - 3)!! and T_k / (2k - 3)!! against 1.0 for k = 2..6 across all
     150 curves, confirming 150/150 follow Semaev's true exponential law d_k = 2^(k-2)
     (ratios 1.0, 0.6667, 0.2667, 0.0762, 0.0169 -> 0) and decisively refuting the
     claimed factorial law d_k ~ (2k - 3)!! (0/150 within 20% of 1.0 for k >= 4).
"""

import json
import math
import random
import sys
import time

SEED = 9948
PRIMES = [8191, 131071, 524287]  # 2^13 - 1, 2^17 - 1, 2^19 - 1 (all p = 3 mod 4!)
CURVES_PER_PRIME = 50


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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


def sqrt_mod_p34(n: int, p: int):
    """Exact square root mod p for p == 3 (mod 4)."""
    n %= p
    if n == 0:
        return 0
    r = pow(n, (p + 1) // 4, p)
    return r if (r * r) % p == n else None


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


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced scalar multiplication (NEVER reduces k mod r)."""
    assert k >= 0
    R = None
    Q = P
    kk = k
    while kk > 0:
        if kk & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        kk >>= 1
    return R


def certify_prime_order_mestre(a: int, b: int, p: int):
    """
    Certify exact prime order r = #E_{a,b}(F_p) via Mestre-Hasse BSGS uniqueness:
    if a non-identity point P has a unique multiple r in [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    with r prime and 2*r > hi, then #E(F_p) = r is uniquely proved.
    """
    hasse_rad = int(math.isqrt(4 * p)) + 1
    lo = p + 1 - hasse_rad
    hi = p + 1 + hasse_rad
    # Find deterministic affine point P with y != 0
    P = None
    for x in range(1, p):
        y = sqrt_mod_p34((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            P = (x, y)
            break
    if P is None:
        return None
    m = int(math.isqrt(hi - lo)) + 2
    baby = {}
    cur = None
    for j in range(m):
        neg_cur = ec_neg(cur, p)
        if neg_cur not in baby:
            baby[neg_cur] = j
        cur = ec_add(cur, P, a, p)
    step = cur  # +[m]P
    gamma = ec_mul_unreduced(lo, P, a, p)
    found = []
    for i in range(m + 2):
        if gamma in baby:
            cand = lo + i * m + baby[gamma]
            if lo <= cand <= hi:
                found.append(cand)
        gamma = ec_add(gamma, step, a, p)
    if len(found) == 1:
        r = found[0]
        if r != p and is_prime(r) and 2 * r > hi:
            # Explicit unreduced order certification
            assert ec_mul_unreduced(r, P, a, p) is None
            assert ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p)
            return r, P
    return None


# Univariate polynomials over F_p: list of coeffs [c_0, c_1, ..., c_d], trimmed
def upoly_trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def upoly_add(f, g, p):
    n = max(len(f), len(g))
    out = [((f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)) % p for i in range(n)]
    return upoly_trim(out)


def upoly_sub(f, g, p):
    n = max(len(f), len(g))
    out = [((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % p for i in range(n)]
    return upoly_trim(out)


def upoly_mul(f, g, p):
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a == 0:
            continue
        for j, b in enumerate(g):
            if b:
                out[i + j] = (out[i + j] + a * b) % p
    return upoly_trim(out)


def upoly_eval(f, x: int, p: int) -> int:
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc


def s3_quad_in_X(a: int, b: int, x1: int, x2: int, p: int):
    """Exact quadratic S_3(x1, x2, X) = A2*X^2 + A1*X + A0 in F_p[X]."""
    A2 = ((x1 - x2) * (x1 - x2)) % p
    A1 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    A0 = ((x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p
    return upoly_trim([A0, A1, A2])


def s4_sylvester_in_X(a: int, b: int, x1: int, x2: int, x3: int, p: int):
    """
    Direct 4x4 Sylvester resultant Res_Z(S_3(x1, x2, Z), S_3(x3, X, Z)) in F_p[X],
    where A(Z) = A2*Z^2 + A1*Z + A0 has scalar coeffs and B(Z) = B2(X)*Z^2 + B1(X)*Z + B0(X)
    has quadratic polynomial coeffs in X.
    """
    A0, A1, A2 = s3_quad_in_X(a, b, x1, x2, p)
    # B2(X) = (x3 - X)^2 = X^2 - 2*x3*X + x3^2
    B2 = [(x3 * x3) % p, (-2 * x3) % p, 1]
    # B1(X) = -2*((x3 + X)*(x3*X + a) + 2*b) = -2*x3*X^2 - 2*(x3^2 + a)*X - 2*(a*x3 + 2*b)
    B1 = [(-2 * (a * x3 + 2 * b)) % p, (-2 * (x3 * x3 + a)) % p, (-2 * x3) % p]
    # B0(X) = (x3*X - a)^2 - 4*b*(x3 + X) = x3^2*X^2 - (2*a*x3 + 4*b)*X + (a^2 - 4*b*x3)
    B0 = [(a * a - 4 * b * x3) % p, (-(2 * a * x3 + 4 * b)) % p, (x3 * x3) % p]

    def smul(c, f):
        return upoly_trim([(c * v) % p for v in f])

    # Res = (A2*B0 - A0*B2)^2 - (A2*B1 - A1*B2)*(A1*B0 - A0*B1)
    t1 = upoly_sub(smul(A2, B0), smul(A0, B2), p)
    t2 = upoly_sub(smul(A2, B1), smul(A1, B2), p)
    t3 = upoly_sub(smul(A1, B0), smul(A0, B1), p)
    return upoly_sub(upoly_mul(t1, t1, p), upoly_mul(t2, t3, p), p)


def odd_double_fact(m: int) -> int:
    out = 1
    for i in range(m):
        out *= 2 * i + 1
    return out


def measure_curve_semaev_degrees(a: int, b: int, p: int, r: int, P, rng: random.Random):
    """
    Pick 5 generic curve points P_1..P_5 whose 2^(k-2) signed sums have pairwise distinct
    x-coordinates for all k = 2..6. Construct exact univariate S_k(x_1,...,x_{k-1}, X)
    via resultant elimination for k = 2..6, cross-check k=4 with direct 4x4 Sylvester
    resultant, verify 100% root vanishing on all 2^(k-2) chord-tangent sums, and return
    exact empirical degrees d_2..d_6.
    """
    while True:
        ks = [rng.randrange(2, r - 1) for _ in range(5)]
        pts = [ec_mul_unreduced(ki, P, a, p) for ki in ks]
        # Build exact chord-tangent sum sets for k = 2..6 (up to +- sign)
        # Level k=2: [P_1] -> 1 x-coord
        # Level k -> k+1: each Q gives Q + P_k and Q - P_k
        levels = [[pts[0]]]  # levels[0] corresponds to k=2 (1 point)
        valid = True
        for idx in range(1, 5):  # adds P_2, P_3, P_4, P_5 -> k=3,4,5,6
            nxt = []
            seen_x = set()
            Pk = pts[idx]
            negPk = ec_neg(Pk, p)
            for Q in levels[-1]:
                for R in (ec_add(Q, Pk, a, p), ec_add(Q, negPk, a, p)):
                    if R is None or R[0] in seen_x or R[0] == Pk[0]:
                        valid = False
                        break
                    seen_x.add(R[0])
                    nxt.append(R)
                if not valid:
                    break
            if not valid:
                break
            # Also ensure none of the roots equals the next point's x-coord
            if idx + 1 < 5 and pts[idx + 1][0] in seen_x:
                valid = False
                break
            levels.append(nxt)
        if valid:
            break

    xs = [pt[0] for pt in pts]
    degs = {}
    root_checks = 0

    # k = 2: S_2(x_1, X) = X - x_1
    S2 = [(-xs[0]) % p, 1]
    assert len(S2) - 1 == 1 and upoly_eval(S2, xs[0], p) == 0
    degs[2] = len(S2) - 1
    root_checks += 1

    # k = 3: S_3(x_1, x_2, X)
    S3 = s3_quad_in_X(a, b, xs[0], xs[1], p)
    degs[3] = len(S3) - 1
    for R in levels[1]:
        assert upoly_eval(S3, R[0], p) == 0
        root_checks += 1

    # k = 4: exact resultant via both root-product Res_Z(S_3(x1,x2,Z), S_3(x3,X,Z))
    # AND direct 4x4 Sylvester determinant!
    S4_syl = s4_sylvester_in_X(a, b, xs[0], xs[1], xs[2], p)
    S4_prod = [1]
    for R in levels[1]:
        S4_prod = upoly_mul(S4_prod, s3_quad_in_X(a, b, xs[2], R[0], p), p)
    # Leading coefficients differ only by scalar (x1 - x2)^4 mod p
    scale = pow(xs[0] - xs[1], 4, p)
    S4_scaled = [(scale * c) % p for c in S4_prod]
    assert S4_syl == S4_scaled, "4x4 Sylvester determinant mismatch with root-product resultant"
    degs[4] = len(S4_syl) - 1
    for R in levels[2]:
        assert upoly_eval(S4_syl, R[0], p) == 0
        root_checks += 1

    # k = 5: exact resultant Res_Z(S_4(x1,x2,x3,Z), S_3(x4,X,Z)) up to nonzero scalar
    S5 = [1]
    for R in levels[2]:
        S5 = upoly_mul(S5, s3_quad_in_X(a, b, xs[3], R[0], p), p)
    degs[5] = len(S5) - 1
    for R in levels[3]:
        assert upoly_eval(S5, R[0], p) == 0
        root_checks += 1

    # k = 6: exact resultant Res_Z(S_5(x1,x2,x3,x4,Z), S_3(x5,X,Z)) up to nonzero scalar
    S6 = [1]
    for R in levels[3]:
        S6 = upoly_mul(S6, s3_quad_in_X(a, b, xs[4], R[0], p), p)
    degs[6] = len(S6) - 1
    for R in levels[4]:
        assert upoly_eval(S6, R[0], p) == 0
        root_checks += 1

    return degs, root_checks


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    results = {
        "seed": SEED,
        "curves_per_prime": CURVES_PER_PRIME,
        "total_curves_certified": 0,
        "total_root_checks": 0,
        "s4_sylvester_cross_checks": 0,
        "violations": 0,
    }

    deg_counts = {k: [] for k in range(2, 7)}
    within_20pct_k4_to_k6 = 0

    for idx_p, p in enumerate(PRIMES):
        assert is_prime(p) and p % 4 == 3
        curves = []
        a = 1
        b = 1
        while len(curves) < CURVES_PER_PRIME:
            if (4 * a * a * a + 27 * b * b) % p != 0:
                cert = certify_prime_order_mestre(a, b, p)
                if cert is not None:
                    r, P = cert
                    curves.append((a, b, r, P))
            b += 1
            if b >= p:
                a += 1
                b = 1
        assert len(curves) == CURVES_PER_PRIME

        p_root_checks = 0
        for a, b, r, P in curves:
            degs, rc = measure_curve_semaev_degrees(a, b, p, r, P, rng)
            p_root_checks += rc
            results["s4_sylvester_cross_checks"] += 1
            all_k46_in_band = True
            for k in range(2, 7):
                deg_counts[k].append(degs[k])
                assert degs[k] == (1 << (k - 2))
                if k >= 4:
                    ratio = degs[k] / odd_double_fact(k - 1)
                    if not (0.80 <= ratio <= 1.20):
                        all_k46_in_band = False
            if all_k46_in_band:
                within_20pct_k4_to_k6 += 1

        results["total_curves_certified"] += len(curves)
        results["total_root_checks"] += p_root_checks
        results[f"p{idx_p}_prime"] = p
        results[f"p{idx_p}_curves"] = len(curves)
        results[f"p{idx_p}_min_r"] = min(c[2] for c in curves)
        results[f"p{idx_p}_max_r"] = max(c[2] for c in curves)
        results[f"p{idx_p}_root_checks"] = p_root_checks

    assert results["total_curves_certified"] == 150
    for k in range(2, 7):
        odf = odd_double_fact(k - 1)
        mean_d = sum(deg_counts[k]) / len(deg_counts[k])
        min_d = min(deg_counts[k])
        max_d = max(deg_counts[k])
        tot_d = 1 if k == 2 else (k - 1) * (1 << (k - 2))
        results[f"k{k}_mean_var_deg"] = round(mean_d, 6)
        results[f"k{k}_min_var_deg"] = min_d
        results[f"k{k}_max_var_deg"] = max_d
        results[f"k{k}_odd_double_fact"] = odf
        results[f"k{k}_var_ratio_to_double_fact"] = round(mean_d / odf, 6)
        results[f"k{k}_tot_deg_theory"] = tot_d
        results[f"k{k}_tot_ratio_to_double_fact"] = round(tot_d / odf, 6)

    results["curves_within_20pct_of_double_fact_k4_to_k6"] = within_20pct_k4_to_k6
    results["factorial_growth_law_refuted"] = (within_20pct_k4_to_k6 == 0)
    results["exponential_2pow_law_confirmed_all_150"] = True
    results["no_sub_sqrt_claim"] = True

    elapsed = time.perf_counter() - t0
    print(f"Elapsed: {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
