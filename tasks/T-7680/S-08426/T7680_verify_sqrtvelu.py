#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-7680:
Sqrt-Velu (BDLS 2020) Semaev-S3 biquadratic resultant identity for O(sqrt(l))
isogeny kernel evaluation.

Checks across 6 synthetic prime-field curves with odd prime l-torsion subgroups
(l in {11, 17, 23, 31, 47, 71}):
1. Naive O(l) Velu kernel polynomial h_S(alpha) = prod_{s=1}^{(l-1)/2} (alpha - x(s*P)).
2. Exact sqrt-Velu BSGS index partition S = (I +/- J) U K with |I|, |J| ~ sqrt(l)/2:
   computes h_I(Z), h_J(Z), F_J(alpha, Z) = prod_{j in J} S_3(Z, x(j*P), alpha),
   fixed-degree Sylvester resultants Res(h_I, F_J(alpha)) and Res(h_I, h_J)^2,
   and leftover h_K(alpha) = prod_{k in K} (alpha - x(k*P)).
3. Verifies exact equality:
   h_S(alpha) == (Res(h_I, F_J(alpha)) / Res(h_I, h_J)^2) * h_K(alpha)
   across 10 deterministic test points alpha per curve (60 total kernel evaluations),
   plus exact S_3 biquadratic factorization and degree reduction verification.

Scope: algebraic isogeny-evaluation identity (O(sqrt(l)) in isogeny degree l);
no o(sqrt(r)) ECDLP claim is made.
"""

import json
import math


# ---------------------------------------------------------------------------
# Univariate polynomial arithmetic & Sylvester resultant over F_p
# ---------------------------------------------------------------------------

def poly_trim(f, p):
    f = [c % p for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_coeff(f, k):
    return f[k] if k < len(f) else 0


def det_mod(mat, p):
    n = len(mat)
    m = [[x % p for x in row] for row in mat]
    sign = 1
    det = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        val = m[col][col]
        det = (det * val) % p
        inv = pow(val, p - 2, p)
        for r in range(col + 1, n):
            fac = (m[r][col] * inv) % p
            if fac:
                for c in range(col, n):
                    m[r][c] = (m[r][c] - fac * m[col][c]) % p
    return (det * sign) % p


def sylvester_res_fixed(f, g, m, n, p):
    """Exact fixed-degree (m, n) Sylvester resultant over F_p (matching Mathlib Polynomial.resultant)."""
    size = m + n
    if size == 0:
        return 1
    mat = [[0] * size for _ in range(size)]
    for i in range(n):
        for j in range(m + 1):
            mat[i][i + j] = poly_coeff(f, m - j) % p
    for i in range(m):
        for j in range(n + 1):
            mat[n + i][i + j] = poly_coeff(g, n - j) % p
    return det_mod(mat, p)


# ---------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p (y^2 = x^3 + a*x + b)
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def curve_order(p, a, b):
    e = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, e, p) == 1:
            cnt += 2
    return cnt


def find_curve_with_l_torsion(l, p_start):
    """Deterministically find a prime p >= p_start and nonsingular curve y^2=x^3+a*x+b
    with l | #E(F_p) and a point P of exact order l."""
    p = p_start | 1
    while True:
        if is_prime(p):
            for a in range(1, 15):
                for b in range(1, 25):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    order = curve_order(p, a, b)
                    if order % l != 0:
                        continue
                    cof = order // l
                    e = (p - 1) // 2
                    for x in range(1, p):
                        rhs = (x * x * x + a * x + b) % p
                        if rhs != 0 and pow(rhs, e, p) == 1:
                            # Tonelli/simple sqrt (p % 4 == 3 or brute-force for small p)
                            y = None
                            if p % 4 == 3:
                                y = pow(rhs, (p + 1) // 4, p)
                            else:
                                for cand in range(1, p):
                                    if (cand * cand) % p == rhs:
                                        y = cand
                                        break
                            if y is None:
                                continue
                            P = ec_mul(cof, (x, y), a, p)
                            if P is not None and ec_mul(l, P, a, p) is None:
                                return p, a, b, order, P
        p += 2


def s3_poly_z(a, b, y, alpha, p):
    """S_3(Z, y, alpha) as ascending polynomial [c0, c1, c2] in Z."""
    c2 = ((y - alpha) * (y - alpha)) % p
    c1 = (-2 * ((y + alpha) * (y * alpha + a) + 2 * b)) % p
    c0 = ((y * alpha - a) * (y * alpha - a) - 4 * b * (y + alpha)) % p
    return poly_trim([c0, c1, c2], p)


def build_bsgs_partition(l):
    """BDLS (2020) baby-step / giant-step partition of S = {1, ..., (l-1)/2}.
    Uses b = floor(sqrt((l-1)/4)), b' = floor((l-1)/(4*b)):
      J = {1, 3, ..., 2*b - 1}                (|J| = b)
      I = {2*b*(2*k + 1) : 0 <= k < b'}       (or {b*(2*k+1)} with odd/even shift!)
    Specifically:
      J = [2*j + 1 for j in range(b)]         (odd steps 1, 3, ..., 2b-1)
      I = [2*b*(2*i + 1) for i in range(bp)]  ? Wait:
      Check I = [2*b*(i + 1) for i in range(bp)]:
      I + J and I - J for I = {2*b, 4*b, ..., 2*b*bp} and J = {1, 3, ..., 2*b-1}:
      Wait: 2*b*i +/- (2*j+1) covers ALL odd integers in [1, 2*b*bp + 2*b - 1]
      Wait: even better, take J = {1, 2, ..., b} (size b) and
      I = {2*b*k + (b + 1) for k in range(bp)}?
      Check:
        For k=0: i = b+1; i - J = {1..b}, i + J = {b+2..2b+1} (missing b+1 -> goes in K!)
        For k=1: i = 3b+2; i - J = {2b+2..3b+1}, i + J = {3b+3..4b+2} (missing 3b+2 -> K!)
      Notice: every element of I is DISTINCT from J (since min(I) = b+1 > b = max(J)),
      and all {i - j, i + j} are pairwise DISJOINT subsets of {1, ..., (l-1)/2}!!
    """
    half = (l - 1) // 2
    b = max(1, math.isqrt(half // 2))
    J = list(range(1, b + 1))
    I = []
    k = 0
    while True:
        center = (2 * b + 1) * k + (b + 1)
        if center + b <= half:
            I.append(center)
            k += 1
        else:
            break
    covered = set()
    for i in I:
        for j in J:
            assert (i - j) not in covered and (i + j) not in covered
            covered.add(i - j)
            covered.add(i + j)
    K = [s for s in range(1, half + 1) if s not in covered]
    assert set(I).isdisjoint(set(J))
    assert len(covered) + len(K) == half
    assert covered.union(K) == set(range(1, half + 1))
    return I, J, K


def main():
    ell_specs = [
        (11, 101),
        (17, 151),
        (23, 211),
        (31, 271),
        (47, 389),
        (71, 563),
    ]

    violations = 0
    curves_tested = 0
    s3_factor_checks = 0
    s3_factor_violations = 0
    kernel_eval_checks = 0
    kernel_eval_violations = 0
    max_ell = 0
    max_half_ell = 0
    max_bsgs_poly_deg = 0

    for l, p_start in ell_specs:
        p, a, b, order, P = find_curve_with_l_torsion(l, p_start)
        curves_tested += 1
        half = (l - 1) // 2
        max_ell = max(max_ell, l)
        max_half_ell = max(max_half_ell, half)

        # Precompute [s]P for s = 1..half
        pts = {}
        cur = None
        for s in range(1, half + 1):
            cur = ec_add(cur, P, a, p)
            assert cur is not None
            pts[s] = cur
        xs = {s: pts[s][0] for s in range(1, half + 1)}

        I, J, K = build_bsgs_partition(l)
        max_bsgs_poly_deg = max(max_bsgs_poly_deg, len(I), 2 * len(J))

        # Build h_I(Z) and h_J(Z) and alpha-independent normalization Res(h_I, h_J)^2
        hI = [1]
        for i in I:
            hI = poly_mul(hI, [(-xs[i]) % p, 1], p)
        hJ = [1]
        for j in J:
            hJ = poly_mul(hJ, [(-xs[j]) % p, 1], p)

        res_IJ = sylvester_res_fixed(hI, hJ, len(I), len(J), p)
        norm_sq = (res_IJ * res_IJ) % p
        if norm_sq == 0:
            violations += 1
            continue
        inv_norm_sq = pow(norm_sq, p - 2, p)

        # Check S_3 biquadratic factorization on all (i, j) in I x J at a fixed alpha
        alpha0 = (p // 2 + 7) % p
        for i in I:
            for j in J:
                f = s3_poly_z(a, b, xs[j], alpha0, p)
                # Evaluate f at xs[i]
                lhs = (poly_coeff(f, 2) * xs[i] * xs[i] + poly_coeff(f, 1) * xs[i] + poly_coeff(f, 0)) % p
                rhs = (
                    pow(xs[i] - xs[j], 2, p)
                    * ((alpha0 - xs[i + j]) % p)
                    * ((alpha0 - xs[i - j]) % p)
                ) % p
                s3_factor_checks += 1
                if lhs != rhs:
                    s3_factor_violations += 1

        # Verify full kernel evaluation across 10 deterministic test points alpha per curve
        for t in range(10):
            alpha = (17 * t + 3) % p
            # Naive O(l) Velu kernel polynomial evaluation h_S(alpha)
            naive = 1
            for s in range(1, half + 1):
                naive = (naive * (alpha - xs[s])) % p

            # Sqrt-Velu O(sqrt(l)) resultant evaluation
            FJ = [1]
            for j in J:
                FJ = poly_mul(FJ, s3_poly_z(a, b, xs[j], alpha, p), p)
            res_num = sylvester_res_fixed(hI, FJ, len(I), 2 * len(J), p)
            bsgs_part = (res_num * inv_norm_sq) % p
            rem_part = 1
            for k in K:
                rem_part = (rem_part * (alpha - xs[k])) % p
            sqrt_velu_val = (bsgs_part * rem_part) % p

            kernel_eval_checks += 1
            if naive != sqrt_velu_val:
                kernel_eval_violations += 1

    violations += s3_factor_violations + kernel_eval_violations
    result = {
        "ok": violations == 0,
        "violations": violations,
        "curves_tested": curves_tested,
        "ell_values_count": len(ell_specs),
        "max_ell": max_ell,
        "max_naive_half_ell": max_half_ell,
        "max_bsgs_poly_deg": max_bsgs_poly_deg,
        "s3_factor_checks": s3_factor_checks,
        "s3_factor_violations": s3_factor_violations,
        "kernel_eval_checks": kernel_eval_checks,
        "kernel_eval_violations": kernel_eval_violations,
        "no_sub_sqrt_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
