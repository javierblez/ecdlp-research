#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-7621:
Unconditional signed-sum iff criterion for the degree-normalized scalar S5 resultant
S5evalFixed(a, b, x0, x1, x2, x3, x4) = Res_{4,2}(S4poly(a, b, x0, x1, x2), S3poly(a, b, x3, x4))
on synthetic short Weierstrass curves y^2 = x^3 + a*x + b over F_p (p > 2).

Scope: pure algebraic/geometric verification on small synthetic curves; no sub-sqrt ECDLP claim.
"""

import json
import time

# ---- Finite field F_p arithmetic ----

def mod_inv(a, p):
    return pow(a % p, p - 2, p)

def poly_trim(f, p):
    f = [c % p for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f

def poly_add(f, g, p):
    n = max(len(f), len(g))
    return poly_trim([(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)], p)

def poly_sub(f, g, p):
    n = max(len(f), len(g))
    return poly_trim([(f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0) for i in range(n)], p)

def poly_mul(f, g, p):
    if not f or not g:
        return []
    res = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                if b:
                    res[i + j] = (res[i + j] + a * b) % p
    return poly_trim(res, p)

def poly_scale(c, f, p):
    c %= p
    if c == 0 or not f:
        return []
    return [(c * x) % p for x in f]

def poly_coeff(f, k):
    return f[k] if k < len(f) else 0

def poly_eval(f, x, p):
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc

def det_scalar(M, p):
    """Exact determinant over F_p via Gaussian elimination."""
    n = len(M)
    A = [[x % p for x in row] for row in M]
    det = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = (-det) % p
        pv = A[col][col]
        det = (det * pv) % p
        inv_pv = mod_inv(pv, p)
        for r in range(col + 1, n):
            if A[r][col] != 0:
                factor = (A[r][col] * inv_pv) % p
                for c in range(col, n):
                    A[r][c] = (A[r][c] - factor * A[col][c]) % p
    return det

# ---- Short Weierstrass curve group law ----

def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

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
        lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def pt_factor(P, p):
    if P is None:
        return [1]
    return [(-P[0]) % p, 1]

def enumerate_affine_reps(a, b, p):
    """Return one affine representative (x, y) for each affine x-coordinate on y^2 = x^3 + ax + b."""
    reps = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                # Check nonsingularity: 2y != 0 or 3x^2 + a != 0
                assert (2 * y) % p != 0 or (3 * x * x + a) % p != 0, "Singular point!"
                reps.append((x, y))
                break
    return reps

# ---- Exact Mathlib-convention S3poly, S4poly, S5evalFixed ----

def S3poly_fp(a, b, x0, x1, p):
    c0 = ((x0 * x1 - a) ** 2 - 4 * b * (x0 + x1)) % p
    c1 = (-2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) % p
    c2 = ((x0 - x1) ** 2) % p
    return poly_trim([c0, c1, c2], p)

def resultant_2_2_poly(f_coeffs, g_coeffs, p):
    """
    Exact (2, 2) Sylvester resultant matching Mathlib Polynomial.resultant f g 2 2
    over the polynomial ring F_p[X], where f_coeffs = [f0, f1, f2] are constants in F_p
    and g_coeffs = [g0, g1, g2] are polynomials in F_p[X].
    """
    f0, f1, f2 = f_coeffs
    g0, g1, g2 = g_coeffs
    # Using exact closed-form expansion from resultant_2_2_eq:
    # g0 * (g0*f2^2 - f1*g1*f2 + f0*g2*f2 + f1^2*g2 - 2*f0*g2*f2)
    # + f0 * (g1^2*f2 - g0*g2*f2 - g1*f1*g2 + f0*g2^2)
    f0f2 = (f0 * f2) % p
    t1 = poly_scale((f2 * f2) % p, g0, p)
    t2 = poly_scale((-f1 * f2) % p, g1, p)
    t3 = poly_scale((f1 * f1 - f0f2) % p, g2, p)
    part1 = poly_mul(g0, poly_add(poly_add(t1, t2, p), t3, p), p)

    u1 = poly_scale(f2, poly_mul(g1, g1, p), p)
    u2 = poly_scale((-f2) % p, poly_mul(g0, g2, p), p)
    u3 = poly_scale((-f1) % p, poly_mul(g1, g2, p), p)
    u4 = poly_scale(f0, poly_mul(g2, g2, p), p)
    part2 = poly_scale(f0, poly_add(poly_add(u1, u2, p), poly_add(u3, u4, p), p), p)
    return poly_add(part1, part2, p)

def S4poly_fp(a, b, x0, x1, x2, p):
    f = S3poly_fp(a, b, x0, x1, p)
    f_coeffs = [poly_coeff(f, 0), poly_coeff(f, 1), poly_coeff(f, 2)]
    # g(Z) = S3poly (C a) (C b) (C x2) X in (F_p[X])[Z]:
    # g2(X) = (x2 - X)^2 = x2^2 - 2*x2*X + X^2
    g2 = poly_trim([(x2 * x2) % p, (-2 * x2) % p, 1], p)
    # g1(X) = -2*((x2 + X)*(x2*X + a) + 2b)
    #       = -2*(x2*X^2 + (x2^2 + a)*X + (a*x2 + 2b))
    g1 = poly_trim([
        (-2 * (a * x2 + 2 * b)) % p,
        (-2 * (x2 * x2 + a)) % p,
        (-2 * x2) % p,
    ], p)
    # g0(X) = (x2*X - a)^2 - 4b*(x2 + X)
    #       = x2^2*X^2 + (-2*a*x2 - 4b)*X + (a^2 - 4*b*x2)
    g0 = poly_trim([
        (a * a - 4 * b * x2) % p,
        (-2 * a * x2 - 4 * b) % p,
        (x2 * x2) % p,
    ], p)
    return resultant_2_2_poly(f_coeffs, [g0, g1, g2], p)

def resultant_4_2_fp(f, g, p):
    """Exact Mathlib Polynomial.resultant f g 4 2 over F_p."""
    M = [[0] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(4):
            if j <= i <= j + 2:
                M[i][j] = poly_coeff(g, i - j)
        for j1 in range(2):
            if j1 <= i <= j1 + 4:
                M[i][4 + j1] = poly_coeff(f, i - j1)
    return det_scalar(M, p)

def has_signed_sum_zero_5(pts, a, p):
    """Exact check for existence of s0..s4 in {+1,-1} with sum s_i P_i = O."""
    P0, P1, P2, P3, P4 = pts
    # Normalize s0 = +1 without loss of generality
    neg = [ec_neg(P, p) for P in pts]
    left = set()
    for s1 in (P1, neg[1]):
        q1 = ec_add(P0, s1, a, p)
        for s2 in (P2, neg[2]):
            left.add(ec_add(q1, s2, a, p))
    for s3 in (P3, neg[3]):
        for s4 in (P4, neg[4]):
            s34 = ec_add(s3, s4, a, p)
            if ec_neg(s34, p) in left:
                return True
    return False

def check_curve(p, a, b, exhaustive_5=True):
    disc = (-16 * (4 * a * a * a + 27 * b * b)) % p
    assert disc != 0, f"Singular curve ({p}, {a}, {b})"
    reps = enumerate_affine_reps(a, b, p)
    n = len(reps)
    two_torsion_xs = [P[0] for P in reps if P[1] == 0]

    # 1. Verify S3poly_factor_unconditional for all pairs
    s3_checked = 0
    s3_violations = 0
    s3_cache = {}
    for i, P0 in enumerate(reps):
        for j, P1 in enumerate(reps):
            f = S3poly_fp(a, b, P0[0], P1[0], p)
            s3_cache[(i, j)] = f
            prod_fac = poly_mul(
                pt_factor(ec_add(P0, P1, a, p), p),
                pt_factor(ec_add(P0, ec_neg(P1, p), a, p), p),
                p,
            )
            # Check f == alpha * prod_fac for some nonzero alpha in F_p
            lead_f = f[-1] if f else 0
            lead_pf = prod_fac[-1] if prod_fac else 0
            ok = False
            if lead_f != 0 and lead_pf != 0 and len(f) == len(prod_fac):
                alpha = (lead_f * mod_inv(lead_pf, p)) % p
                if alpha != 0 and poly_scale(alpha, prod_fac, p) == f:
                    ok = True
            s3_checked += 1
            if not ok:
                s3_violations += 1

    # 2. Verify S4poly_factor_unconditional for all triples
    s4_checked = 0
    s4_violations = 0
    s4_deg_drops = 0
    s4_cache = {}
    for i, P0 in enumerate(reps):
        for j, P1 in enumerate(reps):
            q_plus = ec_add(P0, P1, a, p)
            q_minus = ec_add(P0, ec_neg(P1, p), a, p)
            for k, P2 in enumerate(reps):
                f4 = S4poly_fp(a, b, P0[0], P1[0], P2[0], p)
                s4_cache[(i, j, k)] = f4
                if len(f4) - 1 < 4:
                    s4_deg_drops += 1
                A0 = ec_add(q_plus, P2, a, p)
                A1 = ec_add(q_plus, ec_neg(P2, p), a, p)
                A2 = ec_add(q_minus, P2, a, p)
                A3 = ec_add(q_minus, ec_neg(P2, p), a, p)
                pf = [1]
                for A in (A0, A1, A2, A3):
                    pf = poly_mul(pf, pt_factor(A, p), p)
                ok = False
                if f4 and pf and len(f4) == len(pf):
                    gamma = (f4[-1] * mod_inv(pf[-1], p)) % p
                    if gamma != 0 and poly_scale(gamma, pf, p) == f4:
                        ok = True
                s4_checked += 1
                if not ok:
                    s4_violations += 1

    # 3. Verify S5evalFixed_eq_zero_iff_signed_sum
    s5_checked = 0
    s5_vanishing = 0
    s5_violations = 0
    rep_last_checked = 0
    rep_last_vanishing = 0
    rep_last_2tor_checked = 0
    rep_last_2tor_vanishing = 0
    deg_drop_s4_checked = 0
    deg_drop_s4_vanishing = 0

    # Precompute 3-point signed sums for fast exact oracle
    left_sets = {}
    for i, P0 in enumerate(reps):
        for j, P1 in enumerate(reps):
            q_plus = ec_add(P0, P1, a, p)
            q_minus = ec_add(P0, ec_neg(P1, p), a, p)
            for k, P2 in enumerate(reps):
                left_sets[(i, j, k)] = {
                    ec_add(q_plus, P2, a, p),
                    ec_add(q_plus, ec_neg(P2, p), a, p),
                    ec_add(q_minus, P2, a, p),
                    ec_add(q_minus, ec_neg(P2, p), a, p),
                }

    right_sets = {}
    for l, P3 in enumerate(reps):
        for m, P4 in enumerate(reps):
            b0 = ec_add(P3, P4, a, p)
            b1 = ec_add(P3, ec_neg(P4, p), a, p)
            right_sets[(l, m)] = {b0, ec_neg(b0, p), b1, ec_neg(b1, p)}

    if exhaustive_5:
        pair_indices = [(l, m) for l in range(n) for m in range(n)]
    else:
        # Exhaustive over ALL repeated-last-pair (l == m) + stride sample of distinct pairs
        pair_indices = [(l, l) for l in range(n)] + [
            (l, m) for l in range(n) for m in range(n) if l != m and (l + m) % 3 == 0
        ]

    for i in range(n):
        for j in range(n):
            for k in range(n):
                f4 = s4_cache[(i, j, k)]
                is_deg_drop = (len(f4) - 1 < 4)
                lset = left_sets[(i, j, k)]
                for l, m in pair_indices:
                    g3 = s3_cache[(l, m)]
                    res5 = resultant_4_2_fp(f4, g3, p)
                    oracle = bool(lset & right_sets[(l, m)])
                    if (res5 == 0) != oracle:
                        s5_violations += 1
                    s5_checked += 1
                    if res5 == 0:
                        s5_vanishing += 1
                    if is_deg_drop:
                        deg_drop_s4_checked += 1
                        if res5 == 0:
                            deg_drop_s4_vanishing += 1
                    if l == m:
                        rep_last_checked += 1
                        if res5 == 0:
                            rep_last_vanishing += 1
                        if reps[l][1] == 0:
                            rep_last_2tor_checked += 1
                            if res5 == 0:
                                rep_last_2tor_vanishing += 1

    return {
        "p": p,
        "a": a,
        "b": b,
        "num_affine_x": n,
        "two_torsion_xs": two_torsion_xs,
        "exhaustive_5": exhaustive_5,
        "s3_factor_checked": s3_checked,
        "s3_factor_violations": s3_violations,
        "s4_factor_checked": s4_checked,
        "s4_factor_violations": s4_violations,
        "s4_deg_drop_triples": s4_deg_drops,
        "s5_checked": s5_checked,
        "s5_vanishing": s5_vanishing,
        "s5_violations": s5_violations,
        "repeated_last_pair_checked": rep_last_checked,
        "repeated_last_pair_vanishing": rep_last_vanishing,
        "repeated_last_pair_2torsion_checked": rep_last_2tor_checked,
        "repeated_last_pair_2torsion_vanishing": rep_last_2tor_vanishing,
        "deg_drop_s4_s5_checked": deg_drop_s4_checked,
        "deg_drop_s4_s5_vanishing": deg_drop_s4_vanishing,
    }

def main():
    t0 = time.perf_counter()
    # Synthetic prime-field curves (char != 2) covering 2-torsion (1 or 3 roots) and 0 2-torsion
    curve_specs = [
        (5, 1, 0, True),    # y^2 = x^3 + x (3 affine x, all 3 are 2-torsion; 243 exhaustive 5-tuples)
        (5, 0, 1, True),    # y^2 = x^3 + 1 (3 affine x, 2-torsion at x=4; 243 exhaustive 5-tuples)
        (7, 1, 0, True),    # y^2 = x^3 + x (4 affine x, 2-torsion at x=0; 1024 exhaustive 5-tuples)
        (7, 0, 1, True),    # y^2 = x^3 + 1 (7 affine x, 3 2-torsion points x=3,5,6; 16807 exhaustive 5-tuples)
        (7, 1, 1, True),    # y^2 = x^3 + x + 1 (2 affine x, 0 2-torsion; 32 exhaustive 5-tuples)
        (11, 1, 6, True),   # y^2 = x^3 + x + 6 (6 affine x, 0 2-torsion; 7776 exhaustive 5-tuples)
        (11, 1, 0, False),  # y^2 = x^3 + x (6 affine x, 2-torsion at x=0; all 1296 repeated-last-pair + sampled)
    ]
    results = []
    for p, a, b, ex in curve_specs:
        results.append(check_curve(p, a, b, exhaustive_5=ex))

    elapsed = round(time.perf_counter() - t0, 4)
    totals = {
        "curves_tested": len(results),
        "total_s3_factor_checks": sum(r["s3_factor_checked"] for r in results),
        "total_s3_factor_violations": sum(r["s3_factor_violations"] for r in results),
        "total_s4_factor_checks": sum(r["s4_factor_checked"] for r in results),
        "total_s4_factor_violations": sum(r["s4_factor_violations"] for r in results),
        "total_s5_checks": sum(r["s5_checked"] for r in results),
        "total_s5_vanishing": sum(r["s5_vanishing"] for r in results),
        "total_s5_violations": sum(r["s5_violations"] for r in results),
        "total_repeated_last_pair_checks": sum(r["repeated_last_pair_checked"] for r in results),
        "total_repeated_last_pair_2torsion_checks": sum(r["repeated_last_pair_2torsion_checked"] for r in results),
        "total_deg_drop_s4_s5_checks": sum(r["deg_drop_s4_s5_checked"] for r in results),
        "all_passed": all(
            r["s3_factor_violations"] == 0
            and r["s4_factor_violations"] == 0
            and r["s5_violations"] == 0
            for r in results
        ),
        "elapsed_s": elapsed,
        "scope_note": "Pure algebraic/geometric verification of S5evalFixed signed-sum iff on small synthetic curves; no sub-sqrt ECDLP claim.",
    }
    payload = {"task": "T-7621", "totals": totals, "curves": results}
    assert totals["all_passed"], "Verification failed!"
    print(f"T-7621 unconditional S5evalFixed verifier PASSED in {elapsed}s")
    print(f"  S3 factor checks: {totals['total_s3_factor_checks']} (0 violations)")
    print(f"  S4 factor checks: {totals['total_s4_factor_checks']} (0 violations)")
    print(
        f"  S5 iff checks:    {totals['total_s5_checks']} "
        f"({totals['total_s5_vanishing']} vanishing, "
        f"{totals['total_repeated_last_pair_checks']} repeated-last-pair, "
        f"{totals['total_repeated_last_pair_2torsion_checks']} 2-torsion last-pair, "
        f"{totals['total_deg_drop_s4_s5_checks']} deg-dropped S4, 0 violations)"
    )
    print("ECDLP_RESULT_JSON:" + json.dumps(payload, separators=(",", ":")))

if __name__ == "__main__":
    main()
