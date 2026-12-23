#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7620 (S4/S5 common-root chains & S3 signed-sum bridge).

Verifies on 5 synthetic small nonsingular short Weierstrass curves E/F_p:
  1. S3 chord factorization S3(x1,x2,z) == (x1-x2)^2 * (z - x(P1+P2)) * (z - x(P1-P2))
     and affine signed-sum iff (x1 != x2) over all affine point triples;
  2. S3 doubling factorization S3(x1,x1,z) == -4*y1^2 * (z - x([2]P1))
     and affine doubling signed-sum iff (2*y1 != 0);
  3. S4 (2,2)-Sylvester resultant matches closed-form formula, leading t^4 coeff of
     S4Poly(x1,x2,x3) equals S3(x1,x2,x3)^2, exact F_{p^2} common-root iff for S4 = 0,
     and 4-point signed-sum -> S4 = 0 bridge;
  4. S5 (4,2)-Sylvester resultant common-root chain and 5-point signed-sum -> S5 = 0 bridge,
     plus exact F_{p^2} common-root iff check for S5 = 0.

No named-curve parameters and no sub-sqrt ECDLP claim.
"""
from __future__ import annotations

import json
import random
import time

# Synthetic small nonsingular short Weierstrass curves (p, a, b)
CURVES = [
    (7, 1, 1),
    (11, 1, 6),
    (13, 2, 3),
    (17, 3, 5),
    (19, 0, 2),
]


def inv_mod(x: int, p: int) -> int:
    return pow(x % p, -1, p)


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
        lam = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def s3_eval(a: int, b: int, x: int, y: int, z: int, p: int) -> int:
    return (
        (x - y) ** 2 * z * z
        - 2 * ((x + y) * (x * y + a) + 2 * b) * z
        + ((x * y - a) ** 2 - 4 * b * (x + y))
    ) % p


def pair_abc(a: int, b: int, x: int, y: int, p: int):
    A = (x - y) ** 2 % p
    B = (-2 * ((x + y) * (x * y + a) + 2 * b)) % p
    C = ((x * y - a) ** 2 - 4 * b * (x + y)) % p
    return A, B, C


def s3_poly(a: int, b: int, x: int, y: int, p: int):
    A, B, C = pair_abc(a, b, x, y, p)
    return [C, B, A]


def poly_add(f, g, p: int):
    n = max(len(f), len(g))
    return [((f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)) % p for i in range(n)]


def poly_sub(f, g, p: int):
    n = max(len(f), len(g))
    return [((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % p for i in range(n)]


def poly_scale(f, c: int, p: int):
    return [(c * x) % p for x in f]


def poly_mul(f, g, p: int):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                out[i + j] = (out[i + j] + x * y) % p
    return out


def poly_eval(f, x: int, p: int) -> int:
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc


def det_mod(M, p: int) -> int:
    n = len(M)
    A = [[x % p for x in row] for row in M]
    det = 1
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] % p != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = (-det) % p
        val = A[i][i] % p
        det = (det * val) % p
        iv = inv_mod(val, p)
        for r in range(i + 1, n):
            if A[r][i] % p != 0:
                fac = (A[r][i] * iv) % p
                for c in range(i, n):
                    A[r][c] = (A[r][c] - fac * A[i][c]) % p
    return det % p


def sylv_res(f, g, m: int, n: int, p: int) -> int:
    """Ascending-degree (m+n)x(m+n) Sylvester resultant matching SemaevBridge.sylvRes."""
    fp = f + [0] * max(0, m + 1 - len(f))
    gp = g + [0] * max(0, n + 1 - len(g))
    sz = m + n
    M = [[0] * sz for _ in range(sz)]
    for r in range(sz):
        for j in range(n):
            if j <= r <= j + m:
                M[r][j] = fp[r - j] % p
        for k in range(m):
            if k <= r <= k + n:
                M[r][n + k] = gp[r - k] % p
    return det_mod(M, p)


def s4_formula(a: int, b: int, x1: int, x2: int, x3: int, x4: int, p: int) -> int:
    A1, B1, C1 = pair_abc(a, b, x1, x2, p)
    A2, B2, C2 = pair_abc(a, b, x3, x4, p)
    return ((A1 * C2 - C1 * A2) ** 2 - (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)) % p


def s4_poly(a: int, b: int, x1: int, x2: int, x3: int, p: int):
    A1, B1, C1 = pair_abc(a, b, x1, x2, p)
    A2 = [(x3 * x3) % p, (-2 * x3) % p, 1]
    B2 = [(-2 * (x3 * a + 2 * b)) % p, (-2 * (x3 * x3 + a)) % p, (-2 * x3) % p]
    C2 = [(a * a - 4 * b * x3) % p, (-2 * x3 * a - 4 * b) % p, (x3 * x3) % p]
    P = poly_sub(poly_scale(C2, A1, p), poly_scale(A2, C1, p), p)
    Q = poly_sub(poly_scale(B2, A1, p), poly_scale(A2, B1, p), p)
    R = poly_sub(poly_scale(C2, B1, p), poly_scale(B2, C1, p), p)
    out = poly_sub(poly_mul(P, P, p), poly_mul(Q, R, p), p)
    return (out + [0] * 5)[:5]


def find_nonresidue(p: int) -> int:
    for d in range(2, p):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise RuntimeError("no QNR")


def fp2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_mul(u, v, d, p):
    return ((u[0] * v[0] + d * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def poly_eval_fp2(coeffs, z, d, p):
    acc = (0, 0)
    for c in reversed(coeffs):
        acc = fp2_add(fp2_mul(acc, z, d, p), (c % p, 0), p)
    return acc


def quad_roots_fp2(coeffs, d, p):
    """Exact roots in F_{p^2} = F_p[sqrt(d)] of c0 + c1*t + c2*t^2 with c2 != 0."""
    c0, c1, c2 = coeffs[0] % p, coeffs[1] % p, coeffs[2] % p
    assert c2 != 0
    disc = (c1 * c1 - 4 * c2 * c0) % p
    inv2a = inv_mod(2 * c2, p)
    if disc == 0:
        r = ((-c1) * inv2a) % p
        return [(r, 0)]
    if pow(disc, (p - 1) // 2, p) == 1:
        # find sqrt in F_p
        s = next(y for y in range(1, p) if (y * y) % p == disc)
        return [(((-c1 + s) * inv2a) % p, 0), (((-c1 - s) * inv2a) % p, 0)]
    # disc / d is a QR in F_p
    q = (disc * inv_mod(d, p)) % p
    s = next(y for y in range(1, p) if (y * y) % p == q)
    r0 = ((-c1) * inv2a) % p
    r1 = (s * inv2a) % p
    return [(r0, r1), (r0, (-r1) % p)]


def main() -> None:
    t0 = time.time()
    rng = random.Random(7620)
    violations = 0
    s3_chord_checks = 0
    s3_double_checks = 0
    s3_signed_iff_checks = 0
    s4_formula_checks = 0
    s4_lead_coeff_checks = 0
    s4_fp2_iff_checks = 0
    s4_signed_bridge_checks = 0
    s5_fp2_iff_checks = 0
    s5_chain_bridge_checks = 0

    for p, a, b in CURVES:
        assert (4 * a ** 3 + 27 * b ** 2) % p != 0
        d_qnr = find_nonresidue(p)
        pts = []
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            for y in range(p):
                if (y * y) % p == rhs:
                    pts.append((x, y))

        # 1. Exhaustive S3 chord & doubling factorizations + signed-sum iff on all curves.
        for P1 in pts:
            x1, y1 = P1
            # Doubling check
            if (2 * y1) % p != 0:
                D = ec_add(P1, P1, a, p)
                assert D is not None
                for z in range(p):
                    lhs = s3_eval(a, b, x1, x1, z, p)
                    rhs = (-4 * y1 * y1 * (z - D[0])) % p
                    if lhs != rhs:
                        violations += 1
                    s3_double_checks += 1
                for P3 in pts:
                    x3, _ = P3
                    vanishes = s3_eval(a, b, x1, x1, x3, p) == 0
                    signed_ok = (
                        ec_add(D, P3, a, p) is None
                        or ec_add(D, ec_neg(P3, p), a, p) is None
                    )
                    if vanishes != signed_ok:
                        violations += 1
                    s3_signed_iff_checks += 1

            # Chord check
            for P2 in pts:
                x2, y2 = P2
                if x1 == x2:
                    continue
                Sp = ec_add(P1, P2, a, p)
                Sm = ec_add(P1, ec_neg(P2, p), a, p)
                assert Sp is not None and Sm is not None
                for z in range(p):
                    lhs = s3_eval(a, b, x1, x2, z, p)
                    rhs = ((x1 - x2) ** 2 * (z - Sp[0]) * (z - Sm[0])) % p
                    if lhs != rhs:
                        violations += 1
                    s3_chord_checks += 1

        # Sampled S3 signed-sum iff for distinct x1 != x2
        for _ in range(150):
            P1, P2, P3 = rng.choice(pts), rng.choice(pts), rng.choice(pts)
            if P1[0] == P2[0]:
                continue
            vanishes = s3_eval(a, b, P1[0], P2[0], P3[0], p) == 0
            signed_ok = False
            for s2 in (1, -1):
                Q2 = P2 if s2 == 1 else ec_neg(P2, p)
                S12 = ec_add(P1, Q2, a, p)
                for s3 in (1, -1):
                    Q3 = P3 if s3 == 1 else ec_neg(P3, p)
                    if ec_add(S12, Q3, a, p) is None:
                        signed_ok = True
            if vanishes != signed_ok:
                violations += 1
            s3_signed_iff_checks += 1

        # 2. S4 leading coeff = S3(x1,x2,x3)^2, S4 formula == sylv_res, and F_{p^2} common-root iff.
        for _ in range(120):
            x1, x2, x3, x4 = [rng.randrange(p) for _ in range(4)]
            f4 = s4_poly(a, b, x1, x2, x3, p)
            if f4[4] != (s3_eval(a, b, x1, x2, x3, p) ** 2) % p:
                violations += 1
            s4_lead_coeff_checks += 1
            if poly_eval(f4, x4, p) != s4_formula(a, b, x1, x2, x3, x4, p):
                violations += 1
            r_sylv = sylv_res(s3_poly(a, b, x1, x2, p), s3_poly(a, b, x3, x4, p), 2, 2, p)
            r_form = s4_formula(a, b, x1, x2, x3, x4, p)
            if r_sylv != r_form:
                violations += 1
            s4_formula_checks += 1
            if x1 != x2 and x3 != x4:
                p12 = s3_poly(a, b, x1, x2, p)
                p34 = s3_poly(a, b, x3, x4, p)
                roots12 = quad_roots_fp2(p12, d_qnr, p)
                has_common = any(poly_eval_fp2(p34, rt, d_qnr, p) == (0, 0) for rt in roots12)
                if (r_sylv == 0) != has_common:
                    violations += 1
                s4_fp2_iff_checks += 1

        # 3. 4-point signed-sum bridge -> S4 = 0.
        found4 = 0
        while found4 < 60:
            P1, P2, P3 = rng.choice(pts), rng.choice(pts), rng.choice(pts)
            s2, s3, s4 = rng.choice((1, -1)), rng.choice((1, -1)), rng.choice((1, -1))
            Q2 = P2 if s2 == 1 else ec_neg(P2, p)
            Q3 = P3 if s3 == 1 else ec_neg(P3, p)
            mid = ec_add(P1, Q2, a, p)
            if mid is None:
                continue
            S123 = ec_add(mid, Q3, a, p)
            if S123 is None:
                continue
            P4 = ec_neg(S123, p) if s4 == 1 else S123
            if P1[0] == P2[0] or P3[0] == P4[0]:
                continue
            # Check S3(x1,x2,t)=0, S3(x3,x4,t)=0, and S4(x1,x2,x3,x4)=0.
            t = mid[0]
            if s3_eval(a, b, P1[0], P2[0], t, p) != 0:
                violations += 1
            if s3_eval(a, b, P3[0], P4[0], t, p) != 0:
                violations += 1
            if sylv_res(s3_poly(a, b, P1[0], P2[0], p), s3_poly(a, b, P3[0], P4[0], p), 2, 2, p) != 0:
                violations += 1
            found4 += 1
            s4_signed_bridge_checks += 1

        # 4. S5 (4,2) Sylvester resultant F_{p^2} common-root iff + 5-point signed-sum chain bridge.
        for _ in range(100):
            x1, x2, x3, x4, x5 = [rng.randrange(p) for _ in range(5)]
            if x4 == x5 or s3_eval(a, b, x1, x2, x3, p) == 0:
                continue
            f4 = s4_poly(a, b, x1, x2, x3, p)
            g3 = s3_poly(a, b, x4, x5, p)
            r5 = sylv_res(f4, g3, 4, 2, p)
            roots45 = quad_roots_fp2(g3, d_qnr, p)
            has_common = any(poly_eval_fp2(f4, rt, d_qnr, p) == (0, 0) for rt in roots45)
            if (r5 == 0) != has_common:
                violations += 1
            s5_fp2_iff_checks += 1

        found5 = 0
        for _ in range(400):
            if found5 >= 40:
                break
            P1, P2, P3, P4 = [rng.choice(pts) for _ in range(4)]
            s2, s3, s4, s5 = [rng.choice((1, -1)) for _ in range(4)]
            Q2 = P2 if s2 == 1 else ec_neg(P2, p)
            Q3 = P3 if s3 == 1 else ec_neg(P3, p)
            Q4 = P4 if s4 == 1 else ec_neg(P4, p)
            mid12 = ec_add(P1, Q2, a, p)
            if mid12 is None:
                continue
            S123 = ec_add(mid12, Q3, a, p)
            if S123 is None:
                continue
            S1234 = ec_add(S123, Q4, a, p)
            if S1234 is None:
                continue
            P5 = ec_neg(S1234, p) if s5 == 1 else S1234
            Q5 = P5 if s5 == 1 else ec_neg(P5, p)
            mid45 = ec_add(Q4, Q5, a, p)
            if mid45 is None:
                continue
            x1, x2, x3, x4, x5 = P1[0], P2[0], P3[0], P4[0], P5[0]
            s, t = mid12[0], mid45[0]
            if x1 == x2 or x4 == x5 or x3 == t:
                continue
            if s3_eval(a, b, x1, x2, x3, p) == 0 or s3_eval(a, b, x3, x4, x5, p) == 0:
                continue
            if s3_eval(a, b, x1, x2, s, p) != 0 or s3_eval(a, b, x3, t, s, p) != 0 or s3_eval(a, b, x4, x5, t, p) != 0:
                violations += 1
            f4 = s4_poly(a, b, x1, x2, x3, p)
            g3 = s3_poly(a, b, x4, x5, p)
            if poly_eval(f4, t, p) != 0:
                violations += 1
            if sylv_res(f4, g3, 4, 2, p) != 0:
                violations += 1
            found5 += 1
            s5_chain_bridge_checks += 1

    elapsed = time.time() - t0
    assert elapsed < 30.0
    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": len(CURVES),
        "s3_chord_checks": s3_chord_checks,
        "s3_double_checks": s3_double_checks,
        "s3_signed_iff_checks": s3_signed_iff_checks,
        "s4_formula_checks": s4_formula_checks,
        "s4_lead_coeff_checks": s4_lead_coeff_checks,
        "s4_fp2_iff_checks": s4_fp2_iff_checks,
        "s4_signed_bridge_checks": s4_signed_bridge_checks,
        "s5_fp2_iff_checks": s5_fp2_iff_checks,
        "s5_chain_bridge_checks": s5_chain_bridge_checks,
        "no_sub_sqrt_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
