#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-7617:
General recursive Semaev family (S_3..S_6), S_4/S_5 common-root chain criteria,
affine short-Weierstrass signed-sum bridge, and unconditional signed-sum iff
for the degree-normalized fixed S_5 resultant (including repeated-last-pair
and 2-torsion degeneracies).

Pure algebraic/geometric verification on small synthetic curves;
no solver lower-bound or sub-sqrt ECDLP claim is made.
"""

import json


# ---------------------------------------------------------------------------
# Exact univariate polynomial arithmetic over F_p
# ---------------------------------------------------------------------------

def poly_trim(f, p):
    f = [c % p for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_add(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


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


def poly_eval(f, x, p):
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc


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
            factor = (m[r][col] * inv) % p
            if factor:
                for c in range(col, n):
                    m[r][c] = (m[r][c] - factor * m[col][c]) % p
    return (det * sign) % p


def sylvester_res_fixed(f, g, m, n, p):
    """Fixed-degree (m, n) descending Sylvester resultant over F_p."""
    size = m + n
    mat = [[0] * size for _ in range(size)]
    for i in range(n):
        for j in range(m + 1):
            mat[i][i + j] = poly_coeff(f, m - j) % p
    for i in range(m):
        for j in range(n + 1):
            mat[n + i][i + j] = poly_coeff(g, n - j) % p
    return det_mod(mat, p)


def sylvester_res_poly_2_2(A1, B1, C1, A2, B2, C2, p):
    """Exact (2, 2) Sylvester resultant of polynomials A1*Z^2+B1*Z+C1 and A2*Z^2+B2*Z+C2
    where coefficients are themselves univariate polynomials in X over F_p."""
    t1 = poly_sub(poly_mul(A1, C2, p), poly_mul(C1, A2, p), p)
    t2 = poly_sub(poly_mul(A1, B2, p), poly_mul(B1, A2, p), p)
    t3 = poly_sub(poly_mul(B1, C2, p), poly_mul(C1, B2, p), p)
    return poly_sub(poly_mul(t1, t1, p), poly_mul(t2, t3, p), p)


# ---------------------------------------------------------------------------
# Short Weierstrass curve arithmetic over F_p (y^2 = x^3 + a*x + b)
# ---------------------------------------------------------------------------

def curve_points(a, b, p):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def pt_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def pt_add(P, Q, a, p):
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


def pt_factor(P, p):
    if P is None:
        return [1]
    return [(-P[0]) % p, 1]


# ---------------------------------------------------------------------------
# Semaev S_3, S_4, S_5, S_6 evaluators & polynomials
# ---------------------------------------------------------------------------

def s3_coeffs(a, b, x, y, p):
    A = ((x - y) * (x - y)) % p
    B = (-2 * ((x + y) * (x * y + a) + 2 * b)) % p
    C = ((x * y - a) * (x * y - a) - 4 * b * (x + y)) % p
    return C, B, A  # ascending [c0, c1, c2]


def s3_poly(a, b, x, y, p):
    c0, c1, c2 = s3_coeffs(a, b, x, y, p)
    return poly_trim([c0, c1, c2], p)


def s3_eval(a, b, x, y, z, p):
    c0, c1, c2 = s3_coeffs(a, b, x, y, p)
    return (c2 * z * z + c1 * z + c0) % p


def s4_poly(a, b, x0, x1, x2, p):
    c0, c1, c2 = s3_coeffs(a, b, x0, x1, p)
    A1 = poly_trim([c2], p)
    B1 = poly_trim([c1], p)
    C1 = poly_trim([c0], p)
    # S3(x2, X, Z) as quadratic in Z with polynomial coefficients in X
    A2 = poly_trim([(x2 * x2) % p, (-2 * x2) % p, 1], p)
    B2 = poly_trim([(-2 * (x2 * a + 2 * b)) % p, (-2 * (x2 * x2 + a)) % p, (-2 * x2) % p], p)
    C2 = poly_trim([(a * a - 4 * b * x2) % p, (-2 * x2 * a - 4 * b) % p, (x2 * x2) % p], p)
    return sylvester_res_poly_2_2(A1, B1, C1, A2, B2, C2, p)


def s4_eval(a, b, x0, x1, x2, x3, p):
    return sylvester_res_fixed(s3_poly(a, b, x0, x1, p), s3_poly(a, b, x2, x3, p), 2, 2, p)


def s5_eval_fixed(a, b, x0, x1, x2, x3, x4, p):
    return sylvester_res_fixed(s4_poly(a, b, x0, x1, x2, p), s3_poly(a, b, x3, x4, p), 4, 2, p)


def s5_poly_last(a, b, x0, x1, x2, x3, p):
    """Interpolate univariate t -> S5evalFixed(x0, x1, x2, x3, t) of degree <= 8 over F_p (p > 10)."""
    # Exact Lagrange interpolation on 9 points t = 0..8
    pts = list(range(9))
    vals = [s5_eval_fixed(a, b, x0, x1, x2, x3, t, p) for t in pts]
    res = []
    for i, xi in enumerate(pts):
        if vals[i] == 0:
            continue
        num = [1]
        den = 1
        for j, xj in enumerate(pts):
            if i != j:
                num = poly_mul(num, [(-xj) % p, 1], p)
                den = (den * (xi - xj)) % p
        scale = (vals[i] * pow(den, p - 2, p)) % p
        res = poly_add(res, [(c * scale) % p for c in num], p)
    return poly_trim(res, p)


def s6_eval_fixed(a, b, x0, x1, x2, x3, x4, x5, p):
    f5 = s5_poly_last(a, b, x0, x1, x2, x3, p)
    g3 = s3_poly(a, b, x4, x5, p)
    return sylvester_res_fixed(f5, g3, 8, 2, p)


# ---------------------------------------------------------------------------
# Main verification suite
# ---------------------------------------------------------------------------

def main():
    # Pillar 1: Recursive family degree bounds S_3..S_6 (p = 43 so degree <= 16 interpolates cleanly)
    p_deg = 43
    a_deg, b_deg = 1, 2
    deg_bound_checks = 0
    deg_bound_violations = 0

    # Check S_3 univariate degree <= 2 (and sharp = 2 for distinct x0, x1)
    f3 = s3_poly(a_deg, b_deg, 3, 7, p_deg)
    deg_bound_checks += 1
    if len(f3) - 1 != 2:
        deg_bound_violations += 1

    # Check S_4 univariate degree <= 4 (and sharp = 4 when S3(x0,x1,x2) != 0)
    f4 = s4_poly(a_deg, b_deg, 3, 7, 11, p_deg)
    deg_bound_checks += 1
    if len(f4) - 1 != 4:
        deg_bound_violations += 1

    # Check S_5 univariate degree <= 8 (and sharp = 8 on generic slice)
    f5 = s5_poly_last(a_deg, b_deg, 3, 7, 11, 13, p_deg)
    deg_bound_checks += 1
    if len(f5) - 1 != 8:
        deg_bound_violations += 1

    # Check S_6 univariate degree <= 16 via 18-point Lagrange interpolation on generic slice
    xs6 = list(range(18))
    ys6 = [s6_eval_fixed(a_deg, b_deg, 3, 7, 11, 13, 19, t, p_deg) for t in xs6]
    f6 = []
    for i, xi in enumerate(xs6):
        if ys6[i] == 0:
            continue
        num = [1]
        den = 1
        for j, xj in enumerate(xs6):
            if i != j:
                num = poly_mul(num, [(-xj) % p_deg, 1], p_deg)
                den = (den * (xi - xj)) % p_deg
        scale = (ys6[i] * pow(den, p_deg - 2, p_deg)) % p_deg
        f6 = poly_add(f6, [(c * scale) % p_deg for c in num], p_deg)
    f6 = poly_trim(f6, p_deg)
    deg_bound_checks += 1
    if len(f6) - 1 != 16:
        deg_bound_violations += 1

    # Check S_4 leading coeff identity [t^4] S4Poly(x0,x1,x2) = S3(x0,x1,x2)^2
    lead_coeff_checks = 0
    lead_coeff_violations = 0
    for x0 in range(0, 12, 3):
        for x1 in range(1, 12, 3):
            for x2 in range(2, 12, 3):
                fp = s4_poly(a_deg, b_deg, x0, x1, x2, p_deg)
                lhs = poly_coeff(fp, 4) % p_deg
                rhs = pow(s3_eval(a_deg, b_deg, x0, x1, x2, p_deg), 2, p_deg)
                lead_coeff_checks += 1
                if lhs != rhs:
                    lead_coeff_violations += 1

    # Pillar 1 + Pillar 2: SemaevChain -> eval = 0 and S3/S4/S5 common-root & affine bridge
    # on 5 prime-order synthetic curves
    bridge_curves = [
        (17, 2, 2),
        (23, 1, 1),
        (29, 4, 20),
        (31, 1, 3),
        (43, 1, 2),
    ]
    chain_vanish_checks = 0
    chain_vanish_violations = 0
    s4_chain_iff_checks = 0
    s4_chain_iff_violations = 0

    for p, a, b in bridge_curves:
        pts = curve_points(a, b, p)
        # Dedup by x-coordinate (keep canonical representative)
        by_x = {}
        for P in pts:
            if P[0] not in by_x:
                by_x[P[0]] = P
        reps = [by_x[x] for x in sorted(by_x.keys())][:6]
        # Test SemaevChain n=0 (S3), n=1 (S4), n=2 (S5)
        for i in range(len(reps)):
            for j in range(i + 1, len(reps)):
                P0, P1 = reps[i], reps[j]
                S01 = pt_add(P0, P1, a, p)
                if S01 is not None:
                    # S3 chain
                    chain_vanish_checks += 1
                    if s3_eval(a, b, P0[0], P1[0], S01[0], p) != 0:
                        chain_vanish_violations += 1
                for k in range(len(reps)):
                    P2 = reps[k]
                    if S01 is None:
                        continue
                    S012 = pt_add(S01, P2, a, p)
                    if S012 is not None:
                        # S4 chain via intermediate t = S01[0]
                        chain_vanish_checks += 1
                        if s4_eval(a, b, P0[0], P1[0], P2[0], S012[0], p) != 0:
                            chain_vanish_violations += 1
                        # S4 common-root iff check when pairs are distinct
                        if P0[0] != P1[0] and P2[0] != S012[0]:
                            s4_chain_iff_checks += 1
                            has_root = any(
                                s3_eval(a, b, P0[0], P1[0], t, p) == 0
                                and s3_eval(a, b, P2[0], S012[0], t, p) == 0
                                for t in range(p)
                            )
                            if not has_root:
                                s4_chain_iff_violations += 1
                    # S5 chain via intermediates t = S01[0], u = S012[0]
                    if S012 is not None and k < len(reps):
                        P3 = reps[(k + 1) % len(reps)]
                        S0123 = pt_add(S012, P3, a, p)
                        if S0123 is not None:
                            chain_vanish_checks += 1
                            if s5_eval_fixed(a, b, P0[0], P1[0], P2[0], P3[0], S0123[0], p) != 0:
                                chain_vanish_violations += 1

    # Pillar 3: Unconditional signed-sum iff for S5evalFixed (including repeated-last-pair
    # and 2-torsion curves with y = 0!) across 7 synthetic curves
    uncond_curves = [
        (7, 1, 1),    # small general nonsingular curve
        (11, 1, 6),   # nonsingular curve with 2-torsion point
        (11, 2, 4),   # nonsingular general curve
        (13, 1, 0),   # j=1728 with 2-torsion (0, 0)
        (13, 2, 1),   # nonsingular curve with 2-torsion
        (17, 1, 0),   # j=1728 with three 2-torsion points (0,0), (4,0), (13,0)
        (19, 0, 1),   # j=0 with 2-torsion (18,0)
    ]
    for p, a, b in uncond_curves:
        assert (4 * a * a * a + 27 * b * b) % p != 0, f"Singular curve {(p, a, b)}"

    s3_factor_checks = 0
    s3_factor_violations = 0
    s4_factor_checks = 0
    s4_factor_violations = 0
    s5_uncond_checks = 0
    s5_uncond_vanishing = 0
    s5_uncond_violations = 0
    s5_repeated_last_pair_checks = 0
    s5_repeated_last_pair_2torsion_checks = 0
    s5_deg_drop_s4_checks = 0

    for p, a, b in uncond_curves:
        pts = curve_points(a, b, p)
        by_x = {}
        for P in pts:
            if P[0] not in by_x:
                by_x[P[0]] = P
        xs = sorted(by_x.keys())
        # Cap to 6 x-coordinates per curve (always including all 2-torsion points!)
        two_tors = [x for x in xs if by_x[x][1] == 0]
        others = [x for x in xs if by_x[x][1] != 0]
        chosen_xs = sorted(set(two_tors + others[: max(0, 6 - len(two_tors))]))
        chosen_pts = [by_x[x] for x in chosen_xs]

        # Precompute S3 polynomials and factorizations
        for P0 in chosen_pts:
            for P1 in chosen_pts:
                f = s3_poly(a, b, P0[0], P1[0], p)
                prod = poly_mul(pt_factor(pt_add(P0, P1, a, p), p),
                                pt_factor(pt_add(P0, pt_neg(P1, p), a, p), p), p)
                s3_factor_checks += 1
                if len(f) != len(prod) or not f:
                    s3_factor_violations += 1
                else:
                    lc = f[-1]
                    if [(c * lc) % p for c in prod] != f:
                        s3_factor_violations += 1

        # Precompute S4 polynomials and factorizations
        s4_cache = {}
        for i0, P0 in enumerate(chosen_pts):
            for i1, P1 in enumerate(chosen_pts):
                if i1 < i0:
                    continue
                for i2, P2 in enumerate(chosen_pts):
                    if i2 < i1:
                        continue
                    f4p = s4_poly(a, b, P0[0], P1[0], P2[0], p)
                    s4_cache[(i0, i1, i2)] = f4p
                    prod4 = [1]
                    for s1 in (1, -1):
                        Q1 = P1 if s1 == 1 else pt_neg(P1, p)
                        for s2 in (1, -1):
                            Q2 = P2 if s2 == 1 else pt_neg(P2, p)
                            S = pt_add(pt_add(P0, Q1, a, p), Q2, a, p)
                            prod4 = poly_mul(prod4, pt_factor(S, p), p)
                    s4_factor_checks += 1
                    if len(f4p) != len(prod4) or not f4p:
                        s4_factor_violations += 1
                    else:
                        lc = f4p[-1]
                        if [(c * lc) % p for c in prod4] != f4p:
                            s4_factor_violations += 1

        # Exhaustive S5 unconditional signed-sum iff over unordered triples x unordered pairs
        n_pts = len(chosen_pts)
        # Precompute signed sums for pairs (P3, P4)
        pair_sums = {}
        for i3 in range(n_pts):
            P3 = chosen_pts[i3]
            for i4 in range(i3, n_pts):
                P4 = chosen_pts[i4]
                pair_sums[(i3, i4)] = (
                    s3_poly(a, b, P3[0], P4[0], p),
                    {
                        pt_add(P3, P4, a, p),
                        pt_add(P3, pt_neg(P4, p), a, p),
                        pt_add(pt_neg(P3, p), P4, a, p),
                        pt_add(pt_neg(P3, p), pt_neg(P4, p), a, p),
                    },
                )

        for (i0, i1, i2), f4p in s4_cache.items():
            P0, P1, P2 = chosen_pts[i0], chosen_pts[i1], chosen_pts[i2]
            triple_neg_sums = set()
            for s1 in (1, -1):
                Q1 = P1 if s1 == 1 else pt_neg(P1, p)
                for s2 in (1, -1):
                    Q2 = P2 if s2 == 1 else pt_neg(P2, p)
                    S = pt_add(pt_add(P0, Q1, a, p), Q2, a, p)
                    triple_neg_sums.add(pt_neg(S, p))
            deg4_dropped = (len(f4p) - 1) < 4

            for (i3, i4), (g3p, psums) in pair_sums.items():
                val = sylvester_res_fixed(f4p, g3p, 4, 2, p)
                has_signed_sum = not triple_neg_sums.isdisjoint(psums)
                s5_uncond_checks += 1
                if val == 0:
                    s5_uncond_vanishing += 1
                if i3 == i4:
                    s5_repeated_last_pair_checks += 1
                    if chosen_pts[i3][1] == 0:
                        s5_repeated_last_pair_2torsion_checks += 1
                if deg4_dropped:
                    s5_deg_drop_s4_checks += 1
                if (val == 0) != has_signed_sum:
                    s5_uncond_violations += 1

    total_violations = (
        deg_bound_violations
        + lead_coeff_violations
        + chain_vanish_violations
        + s4_chain_iff_violations
        + s3_factor_violations
        + s4_factor_violations
        + s5_uncond_violations
    )

    result = {
        "ok": total_violations == 0,
        "violations": total_violations,
        "deg_bound_checks_s3_to_s6": deg_bound_checks,
        "deg_bound_violations": deg_bound_violations,
        "s4_lead_coeff_checks": lead_coeff_checks,
        "s4_lead_coeff_violations": lead_coeff_violations,
        "bridge_curves_tested": len(bridge_curves),
        "chain_vanish_checks": chain_vanish_checks,
        "chain_vanish_violations": chain_vanish_violations,
        "s4_chain_iff_checks": s4_chain_iff_checks,
        "s4_chain_iff_violations": s4_chain_iff_violations,
        "uncond_curves_tested": len(uncond_curves),
        "s3_factor_checks": s3_factor_checks,
        "s3_factor_violations": s3_factor_violations,
        "s4_factor_checks": s4_factor_checks,
        "s4_factor_violations": s4_factor_violations,
        "s5_uncond_checks": s5_uncond_checks,
        "s5_uncond_vanishing": s5_uncond_vanishing,
        "s5_uncond_violations": s5_uncond_violations,
        "s5_repeated_last_pair_checks": s5_repeated_last_pair_checks,
        "s5_repeated_last_pair_2torsion_checks": s5_repeated_last_pair_2torsion_checks,
        "s5_deg_drop_s4_checks": s5_deg_drop_s4_checks,
        "no_sub_sqrt_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
