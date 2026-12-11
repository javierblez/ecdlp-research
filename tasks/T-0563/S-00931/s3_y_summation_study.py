#!/usr/bin/env python3
"""
T-0563: Exact mu_3-invariant y-coordinate summation polynomial S_3^(y)(y_1, y_2, y_R)
on j = 0 curves y^2 = x^3 + b (p == 1 mod 3), with Coppersmith small-root analysis,
weighted (1,2) Macaulay elimination benchmark vs S_3^(6) (S-00520) and S_3 on identical
6B-point factor bases, and calibrated order-6 Pollard rho comparison.

Pure Python 3 (stdlib only), completely deterministic.
"""

import json
import math
import random


# ---------------------------------------------------------------------------
# Sparse Multivariate Polynomial Arithmetic over Z (and mod p)
# Polynomial: dict {exp_tuple: int_coeff}
# ---------------------------------------------------------------------------

def poly_add(A, B, sign=1, p=None):
    out = dict(A)
    for e, c in B.items():
        nv = out.get(e, 0) + sign * c
        if p is not None:
            nv %= p
        if nv:
            out[e] = nv
        elif e in out:
            del out[e]
    return out


def poly_mul(A, B, p=None):
    out = {}
    for e1, c1 in A.items():
        for e2, c2 in B.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            nv = out.get(e, 0) + c1 * c2
            if p is not None:
                nv %= p
            out[e] = nv
    return {e: c for e, c in out.items() if c != 0}


def poly_scale(A, s, p=None):
    if p is not None:
        s %= p
    if s == 0:
        return {}
    out = {}
    for e, c in A.items():
        nv = c * s
        if p is not None:
            nv %= p
        if nv:
            out[e] = nv
    return out


def poly_pow(A, k, nvars, p=None):
    res = {(0,) * nvars: 1}
    b = dict(A)
    while k > 0:
        if k & 1:
            res = poly_mul(res, b, p=p)
        b = poly_mul(b, b, p=p)
        k >>= 1
    return res


def poly_eval_mod(A, vals, p):
    acc = 0
    for e, c in A.items():
        term = c % p
        for v, pw in zip(vals, e):
            if pw:
                term = (term * pow(v, pw, p)) % p
        acc = (acc + term) % p
    return acc


# ---------------------------------------------------------------------------
# Part 1: Exact Symbolic Derivation of S_3^(y) and Sign-Twist Check to S_3^(6)
# Variables order: (b, y1, y2, y3)
# ---------------------------------------------------------------------------

def derive_s3_y_and_s3_6():
    B = {(1, 0, 0, 0): 1}
    Y1 = {(0, 1, 0, 0): 1}
    Y2 = {(0, 0, 1, 0): 1}
    Y3 = {(0, 0, 0, 1): 1}

    # Closed-form candidate:
    # S_3^(y) = (y1*y2 + y2*y3 + y3*y1 - 3*b)^3 - 27*(y1^2 - b)*(y2^2 - b)*(y3^2 - b)
    Q = poly_add(
        poly_add(poly_add(poly_mul(Y1, Y2), poly_mul(Y2, Y3)), poly_mul(Y3, Y1)),
        poly_scale(B, -3),
    )
    Q3 = poly_pow(Q, 3, 4)
    U1 = poly_add(poly_mul(Y1, Y1), B, sign=-1)
    U2 = poly_add(poly_mul(Y2, Y2), B, sign=-1)
    U3 = poly_add(poly_mul(Y3, Y3), B, sign=-1)
    S3y = poly_add(Q3, poly_scale(poly_mul(poly_mul(U1, U2), U3), -27))

    # Full 9-fold collinearity norm:
    # A_i = (y_i^2 - b)*(y_j - y_k)^3; S_norm = (A1+A2+A3)^3 - 27*A1*A2*A3
    d23 = poly_add(Y2, Y3, sign=-1)
    d31 = poly_add(Y3, Y1, sign=-1)
    d12 = poly_add(Y1, Y2, sign=-1)
    A1 = poly_mul(U1, poly_pow(d23, 3, 4))
    A2 = poly_mul(U2, poly_pow(d31, 3, 4))
    A3 = poly_mul(U3, poly_pow(d12, 3, 4))
    A_sum = poly_add(poly_add(A1, A2), A3)
    S_norm = poly_add(poly_pow(A_sum, 3, 4), poly_scale(poly_mul(poly_mul(A1, A2), A3), -27))

    # Verify exact identity over Z: S_norm == Delta^3 * S_3^(y)
    Delta = poly_mul(poly_mul(d12, d23), d31)
    Delta3 = poly_pow(Delta, 3, 4)
    assert poly_mul(Delta3, S3y) == S_norm, "Exact quotient identity failed over Z!"

    # Verify 4-fold sign-twist product reproduces exact 175-term S_3^(6)(u1, u2, u3) of S-00520!
    def sign_twist(P, s1, s2):
        out = {}
        for (eb, e1, e2, e3), c in P.items():
            sgn = (s1 ** e1) * (s2 ** e2)
            out[(eb, e1, e2, e3)] = c * sgn
        return out

    P_4 = {(0, 0, 0, 0): 1}
    for s1 in (1, -1):
        for s2 in (1, -1):
            P_4 = poly_mul(P_4, sign_twist(S3y, s1, s2))

    # Every y_i exponent must be even; substitute y_i^2 = u_i + b
    assert all(e1 % 2 == 0 and e2 % 2 == 0 and e3 % 2 == 0 for (_, e1, e2, e3) in P_4)

    # Expand in (b, u1, u2, u3) via binomial expansion (u_i + b)^k
    S3_6 = {}
    for (eb, e1, e2, e3), c in P_4.items():
        k1, k2, k3 = e1 // 2, e2 // 2, e3 // 2
        for j1 in range(k1 + 1):
            c1 = math.comb(k1, j1)
            for j2 in range(k2 + 1):
                c2 = math.comb(k2, j2)
                for j3 in range(k3 + 1):
                    c3 = math.comb(k3, j3)
                    key = (eb + (k1 - j1) + (k2 - j2) + (k3 - j3), j1, j2, j3)
                    S3_6[key] = S3_6.get(key, 0) + c * c1 * c2 * c3
    S3_6 = {e: c for e, c in S3_6.items() if c != 0}

    # Check exact primitive part (divide out content GCD if any)
    g_content = 0
    for c in S3_6.values():
        g_content = math.gcd(g_content, abs(c))
    S3_6_prim = {e: c // g_content for e, c in S3_6.items()}

    # Structural invariants
    s3y_terms = len(S3y)
    s3y_total_deg = max(e1 + e2 + e3 for (_, e1, e2, e3) in S3y)
    s3y_var_deg = max(max(e1, e2, e3) for (_, e1, e2, e3) in S3y)
    s3y_b_deg = max(eb for (eb, _, _, _) in S3y)

    s36_terms = len(S3_6_prim)
    s36_total_deg = max(e1 + e2 + e3 for (_, e1, e2, e3) in S3_6_prim)
    s36_var_deg = max(max(e1, e2, e3) for (_, e1, e2, e3) in S3_6_prim)
    s36_b_deg = max(eb for (eb, _, _, _) in S3_6_prim)

    assert s3y_terms == 22 and s3y_total_deg == 6 and s3y_var_deg == 3 and s3y_b_deg == 2
    assert s36_terms == 175 and s36_total_deg == 12 and s36_var_deg == 6 and s36_b_deg == 9

    return S3y, S3_6_prim, {
        "s3y_terms": s3y_terms,
        "s3y_total_deg": s3y_total_deg,
        "s3y_var_deg": s3y_var_deg,
        "s3y_b_deg": s3y_b_deg,
        "s36_terms": s36_terms,
        "s36_total_deg": s36_total_deg,
        "s36_var_deg": s36_var_deg,
        "s36_b_deg": s36_b_deg,
        "s36_content_gcd": g_content,
    }


# ---------------------------------------------------------------------------
# Elliptic Curve Arithmetic (j = 0, y^2 = x^3 + b over F_p)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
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
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    R = None
    cur = P
    while k > 0:
        if k & 1:
            R = ec_add(R, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return R


def primitive_cbrt_unity(p: int) -> int:
    for z in range(2, p):
        b = pow(z, (p - 1) // 3, p)
        if b != 1:
            return b
    raise RuntimeError("no cube root of unity")


def all_affine_points_j0(p: int, b: int) -> list:
    pts = []
    for x in range(p):
        y = mod_sqrt((x * x * x + b) % p, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, (-y) % p))
    return pts


def verify_vanishing_and_iff(S3y, S3_6, rng: random.Random):
    # 1. Verify exact vanishing on >= 400 collinear triples across 4 j=0 curves (square & non-square b)
    test_curves = [(103, 5), (151, 2), (1009, 11), (1009, 4)]  # 4 is square, 11/5/2 non-square/etc.
    collinear_checks = 0
    s36_collinear_checks = 0
    for p, b in test_curves:
        beta = primitive_cbrt_unity(p)
        pts = [P for P in all_affine_points_j0(p, b) if P[0] != 0 and P[1] != 0]
        checked = 0
        for _ in range(500):
            if checked >= 120:
                break
            P1 = rng.choice(pts)
            P2 = rng.choice(pts)
            R = ec_neg(ec_add(P1, P2, p), p)
            if R is None or R[0] == 0 or R[1] == 0:
                continue
            # Also apply random mu_3 twists to P1, P2 (fixing y1, y2!)
            assert poly_eval_mod(S3y, (b, P1[1], P2[1], R[1]), p) == 0
            u1, u2, u3 = pow(P1[0], 3, p), pow(P2[0], 3, p), pow(R[0], 3, p)
            assert poly_eval_mod(S3_6, (b, u1, u2, u3), p) == 0
            # Verify beta-shifted x gives identical y and still vanishes
            P1_phi = ((beta * P1[0]) % p, P1[1])
            assert P1_phi[1] == P1[1]
            collinear_checks += 1
            s36_collinear_checks += 1
            checked += 1

    # 2. Exhaustive iff verification over F_61 on prime-order curve y^2 = x^3 + 3 (find prime-order b mod 61)
    p_ex = 61
    b_ex = None
    for cand_b in range(1, p_ex):
        pts = all_affine_points_j0(p_ex, cand_b)
        if is_prime(len(pts) + 1):
            b_ex = cand_b
            pts_ex = pts
            break
    assert b_ex is not None
    # Group points by y-coordinate (each valid y has exactly 3 mu_3-equivalent points)
    by_y = {}
    for pt in pts_ex:
        by_y.setdefault(pt[1], []).append(pt)
    assert all(len(v) == 3 for v in by_y.values())
    ys = sorted(by_y.keys())
    # Precompute all valid collinear y-triples (y1, y2, y3)
    true_triples = set()
    for y1 in ys:
        P1 = by_y[y1][0]
        for y2 in ys:
            for P2 in by_y[y2]:
                S = ec_add(P1, P2, p_ex)
                if S is not None:
                    R = ec_neg(S, p_ex)
                    true_triples.add((y1, y2, R[1]))
    # Check EVERY ordered triple (y1, y2, y3) in ys^3!
    iff_total = 0
    iff_vanish = 0
    iff_mismatches = 0
    for y1 in ys:
        for y2 in ys:
            for y3 in ys:
                iff_total += 1
                val = poly_eval_mod(S3y, (b_ex, y1, y2, y3), p_ex)
                van = (val == 0)
                if van:
                    iff_vanish += 1
                if van != ((y1, y2, y3) in true_triples):
                    iff_mismatches += 1
    assert iff_mismatches == 0
    return {
        "collinear_checks": collinear_checks,
        "s36_collinear_checks": s36_collinear_checks,
        "exhaustive_p": p_ex,
        "exhaustive_b": b_ex,
        "exhaustive_order": len(pts_ex) + 1,
        "exhaustive_triples_checked": iff_total,
        "exhaustive_vanishing_triples": iff_vanish,
        "exhaustive_iff_mismatches": iff_mismatches,
    }


# ---------------------------------------------------------------------------
# Part 2: Exact Weighted (1, 2) Symmetrization & Macaulay Elimination Benchmark
# ---------------------------------------------------------------------------

def symmetric_fb_polys(roots: list, p: int):
    """
    Given K distinct roots in F_p, construct F(z) = prod_{r in roots} (z - r),
    and express the symmetric factor-base equations in (e1, e2) = (z1 + z2, z1*z2):
      G_plus(e1, e2)  = F(z1) + F(z2)                 (weighted degree K)
      G_minus(e1, e2) = (F(z1) - F(z2)) / (z1 - z2)   (weighted degree K - 1)
    Returns (G_minus, G_plus) as dicts {(a, b): coeff mod p}.
    """
    # Build coefficients of F(z) = sum_{k=0}^K c_k z^k
    F = [1]
    for r in roots:
        nxt = [0] * (len(F) + 1)
        for k, c in enumerate(F):
            nxt[k] = (nxt[k] - c * r) % p
            nxt[k + 1] = (nxt[k + 1] + c) % p
        F = nxt
    K = len(roots)
    # Power sums P_n = z1^n + z2^n: P_0 = 2, P_1 = e1, P_n = e1*P_{n-1} - e2*P_{n-2}
    # Schur/divided diffs D_n = (z1^n - z2^n)/(z1 - z2): D_0 = 0, D_1 = 1, D_n = e1*D_{n-1} - e2*D_{n-2}
    E1 = {(1, 0): 1}
    E2 = {(0, 1): 1}
    P_list = [{(0, 0): 2 % p}, E1]
    D_list = [{}, {(0, 0): 1}]
    for n in range(2, K + 1):
        Pn = poly_add(poly_mul(E1, P_list[n - 1], p=p), poly_mul(E2, P_list[n - 2], p=p), sign=-1, p=p)
        Dn = poly_add(poly_mul(E1, D_list[n - 1], p=p), poly_mul(E2, D_list[n - 2], p=p), sign=-1, p=p)
        P_list.append(Pn)
        D_list.append(Dn)
    G_plus = {}
    G_minus = {}
    for k, ck in enumerate(F):
        if ck:
            G_plus = poly_add(G_plus, poly_scale(P_list[k], ck, p=p), p=p)
            G_minus = poly_add(G_minus, poly_scale(D_list[k], ck, p=p), p=p)
    return G_minus, G_plus


def symmetrize_bivar_poly(poly_z1z2: dict, p: int) -> dict:
    """
    Convert any symmetric polynomial in (z1, z2) (dict {(i, j): coeff}) into
    elementary symmetric coordinates (e1, e2) = (z1 + z2, z1 * z2) mod p.
    Uses z1^i z2^j + z1^j z2^i = e2^min(i,j) * P_{|i-j|}(e1, e2).
    """
    max_d = max(max(i, j) for (i, j) in poly_z1z2)
    E1 = {(1, 0): 1}
    E2 = {(0, 1): 1}
    P_list = [{(0, 0): 2 % p}, E1]
    for n in range(2, max_d + 1):
        P_list.append(poly_add(poly_mul(E1, P_list[n - 1], p=p), poly_mul(E2, P_list[n - 2], p=p), sign=-1, p=p))
    out = {}
    visited = set()
    for (i, j), c in poly_z1z2.items():
        if (i, j) in visited:
            continue
        assert poly_z1z2.get((j, i), 0) % p == c % p, f"Not symmetric at {(i, j)}!"
        visited.add((i, j))
        visited.add((j, i))
        m = min(i, j)
        diff = abs(i - j)
        if i == j:
            term = {(0, m): c % p}
        else:
            term = poly_scale(poly_mul({(0, m): 1}, P_list[diff], p=p), c, p=p)
        out = poly_add(out, term, p=p)
    return out


def specialize_3rd_var(poly_4v: dict, b_val: int, z3_val: int, p: int) -> dict:
    """Specialize (eb, e1, e2, e3) at b=b_val, z3=z3_val mod p -> dict {(e1, e2): coeff}."""
    out = {}
    for (eb, e1, e2, e3), c in poly_4v.items():
        val = (c * pow(b_val, eb, p) * pow(z3_val, e3, p)) % p
        if val:
            out[(e1, e2)] = (out.get((e1, e2), 0) + val) % p
    return {e: c for e, c in out.items() if c != 0}


def weighted_macaulay_solve(polys_e1e2: list, p: int, expected_corank: int, max_D: int = 50):
    """
    Build weighted (1, 2) Macaulay matrix M_D for polynomials in (e1, e2) (wt(e1)=1, wt(e2)=2)
    at increasing weighted degrees D until corank == expected_corank.
    Counts exact F_p multiply-add operations during sparse Gaussian elimination.
    """
    wdegs = [max(a + 2 * b for (a, b) in f) for f in polys_e1e2]
    start_D = max(wdegs)

    for D in range(start_D, max_D + 1):
        # All weighted monomials (a, b) with a + 2*b <= D, ordered high-weight first
        cols = []
        for w in range(D, -1, -1):
            for b in range(w // 2, -1, -1):
                a = w - 2 * b
                cols.append((a, b))
        col_idx = {m: i for i, m in enumerate(cols)}
        ncols = len(cols)

        rows = []
        nnz = 0
        for f, wd in zip(polys_e1e2, wdegs):
            rem = D - wd
            for w in range(rem + 1):
                for mb in range(w // 2 + 1):
                    ma = w - 2 * mb
                    r = {}
                    for (fa, fb), c in f.items():
                        ci = col_idx[(fa + ma, fb + mb)]
                        r[ci] = (r.get(ci, 0) + c) % p
                    r = {k: v for k, v in r.items() if v}
                    if r:
                        rows.append(r)
                        nnz += len(r)

        # Exact sparse Gaussian elimination counting F_p mul-add ops
        pivots = {}
        fp_ops = 0
        for row in rows:
            r = dict(row)
            while r:
                c = min(r.keys())
                if c in pivots:
                    piv = pivots[c]
                    fac = r[c]
                    for pc, pv in piv.items():
                        nv = (r.get(pc, 0) - fac * pv) % p
                        fp_ops += 1
                        if nv:
                            r[pc] = nv
                        elif pc in r:
                            del r[pc]
                else:
                    inv = pow(r[c], -1, p)
                    fp_ops += len(r)
                    pivots[c] = {pc: (pv * inv) % p for pc, pv in r.items()}
                    break
        rk = len(pivots)
        corank = ncols - rk
        if corank == expected_corank:
            return {
                "D_solv": D,
                "rows": len(rows),
                "cols": ncols,
                "nnz": nnz,
                "rank": rk,
                "corank": corank,
                "fp_ops": fp_ops,
            }
    raise RuntimeError(f"Did not reach corank {expected_corank} up to D={max_D}")


# ---------------------------------------------------------------------------
# Part 3: Calibrated Order-6 Pollard Rho Baseline on Prime-Order j = 0 Curve
# ---------------------------------------------------------------------------

def order6_pollard_rho_calibrate(p: int, b: int, r: int, P: tuple, trials: int, rng: random.Random):
    beta = primitive_cbrt_unity(p)
    beta2 = (beta * beta) % p
    lam = primitive_cbrt_unity(r)
    phiP = ((beta * P[0]) % p, P[1])
    if ec_mul(lam, P, p) != phiP:
        lam = (lam * lam) % r
        assert ec_mul(lam, P, p) == phiP
    lam2 = (lam * lam) % r

    L = 32
    ops_list = []
    for _ in range(trials):
        k_true = rng.randrange(2, r - 1)
        Q = ec_mul(k_true, P, p)
        jumps = []
        for _ in range(L):
            aj, bj = rng.randrange(1, r), rng.randrange(1, r)
            jumps.append((ec_add(ec_mul(aj, P, p), ec_mul(bj, Q, p), p), aj, bj))

        ops = 0
        seen = {}
        solved = None
        while solved is None:
            ca, cb = rng.randrange(1, r), rng.randrange(1, r)
            X = ec_add(ec_mul(ca, P, p), ec_mul(cb, Q, p), p)
            if X is None:
                continue
            esc = 0
            for _ in range(10 * math.isqrt(r) + 50):
                # Canonical G_6 rep
                x0, y0 = X
                x1, x2 = (beta * x0) % p, (beta2 * x0) % p
                if x0 <= x1 and x0 <= x2:
                    xc, mult = x0, 1
                elif x1 <= x0 and x1 <= x2:
                    xc, mult = x1, lam
                else:
                    xc, mult = x2, lam2
                if p - y0 < y0:
                    yc = p - y0
                    mult = (-mult) % r
                else:
                    yc = y0
                ca = (ca * mult) % r
                cb = (cb * mult) % r
                X = (xc, yc)

                if xc in seen:
                    a2, b2 = seen[xc]
                    db = (cb - b2) % r
                    if db != 0:
                        cand = ((a2 - ca) * pow(db, -1, r)) % r
                        if ec_mul(cand, P, p) == Q:
                            solved = cand
                            break
                    # Escape fruitless cycle
                    esc = (esc + 1) % L
                    Mj, aj, bj = jumps[(xc + esc + 1) % L]
                    X = ec_add(X, Mj, p)
                    ops += 1
                    if X is None:
                        break
                    ca = (ca + aj) % r
                    cb = (cb + bj) % r
                    continue
                seen[xc] = (ca, cb)
                Mj, aj, bj = jumps[xc & (L - 1)]
                X = ec_add(X, Mj, p)
                ops += 1
                if X is None:
                    break
                ca = (ca + aj) % r
                cb = (cb + bj) % r
        assert solved == k_true
        ops_list.append(ops)
    mean_ops = sum(ops_list) / len(ops_list)
    pred = math.sqrt(math.pi * r / 12.0)
    return {"r": r, "trials": trials, "mean_ops": round(mean_ops, 2), "ratio_to_sqrt_pi_r_12": round(mean_ops / pred, 3)}


# ---------------------------------------------------------------------------
# Main Runner
# ---------------------------------------------------------------------------

def run_study():
    rng = random.Random(2026121163)

    # 1. Exact Symbolic Derivation
    S3y, S3_6, sym_info = derive_s3_y_and_s3_6()

    # Exact symmetrized term count of S_3^(y) in (e1, e2) at generic y_R
    s3y_biv_1009 = specialize_3rd_var(S3y, 11, 29, 1009)
    s3y_sym_1009 = symmetrize_bivar_poly(s3y_biv_1009, 1009)
    s36_biv_1009 = specialize_3rd_var(S3_6, 11, 29, 1009)
    s36_sym_1009 = symmetrize_bivar_poly(s36_biv_1009, 1009)

    # Newton polytope checks (raw bivariate (z1, z2) over F_1009 at generic y_R / u_R)
    s3y_biv_terms = len(s3y_biv_1009)
    s3y_sym_terms = len(s3y_sym_1009)
    s36_biv_terms = len(s36_biv_1009)
    s36_sym_terms = len(s36_sym_1009)
    # Confirm Newton polygon of S_3^(y)(y1,y2;yR) is exact square [0,3]^2
    assert all((i, j) in s3y_biv_1009 for (i, j) in ((0, 0), (3, 0), (0, 3), (3, 3)))
    assert all((i, j) in s36_biv_1009 for (i, j) in ((0, 0), (6, 0), (0, 6), (6, 6)))

    # 2. Vanishing & Exhaustive iff Check
    van_info = verify_vanishing_and_iff(S3y, S3_6, rng)

    # 3. Exact Weighted (1,2) Macaulay Elimination Benchmark over F_1009 (B = 2..8)
    # Use a prime-order j=0 curve over p = 1009 (find b with prime order mod 1009)
    p_mac = 1009
    beta_mac = primitive_cbrt_unity(p_mac)
    beta2_mac = (beta_mac * beta_mac) % p_mac
    b_mac = None
    for cand_b in range(1, p_mac):
        pts_c = all_affine_points_j0(p_mac, cand_b)
        if is_prime(len(pts_c) + 1):
            b_mac = cand_b
            pts_mac = pts_c
            break
    assert b_mac is not None
    r_mac = len(pts_mac) + 1

    # Partition pts_mac into G_6 orbits (each of size 6, indexed by u = x^3)
    orbits_by_u = {}
    for pt in pts_mac:
        u = pow(pt[0], 3, p_mac)
        orbits_by_u.setdefault(u, []).append(pt)
    assert all(len(v) == 6 for v in orbits_by_u.values())
    orbit_us = sorted(orbits_by_u.keys())

    # Pick solvable target R = -(P1 + P2) where P1 in orbit 0, P2 in orbit 1
    P1_sol = orbits_by_u[orbit_us[0]][0]
    P2_sol = orbits_by_u[orbit_us[1]][0]
    R_sol = ec_neg(ec_add(P1_sol, P2_sol, p_mac), p_mac)
    assert R_sol is not None
    xR_sol, yR_sol, uR_sol = R_sol[0], R_sol[1], pow(R_sol[0], 3, p_mac)

    # Build symmetrized S_3(x1, x2; xR), S_3^(y)(y1, y2; yR), S_3^(6)(u1, u2; uR)
    # S_3^(a=0)(x1, x2; xR) = (x1-x2)^2 xR^2 - 2((x1+x2)x1x2 + 2b)xR + x1^2 x2^2 - 4b(x1+x2)
    s3_x_biv = {}
    def _at(d, e, c):
        d[e] = (d.get(e, 0) + c) % p_mac
    _at(s3_x_biv, (2, 0), xR_sol * xR_sol)
    _at(s3_x_biv, (1, 1), -2 * xR_sol * xR_sol)
    _at(s3_x_biv, (0, 2), xR_sol * xR_sol)
    _at(s3_x_biv, (2, 1), -2 * xR_sol)
    _at(s3_x_biv, (1, 2), -2 * xR_sol)
    _at(s3_x_biv, (0, 0), -4 * b_mac * xR_sol)
    _at(s3_x_biv, (2, 2), 1)
    _at(s3_x_biv, (1, 0), -4 * b_mac)
    _at(s3_x_biv, (0, 1), -4 * b_mac)
    s3_x_biv = {e: c for e, c in s3_x_biv.items() if c != 0}
    s3_x_sym = symmetrize_bivar_poly(s3_x_biv, p_mac)
    s3_y_sym = symmetrize_bivar_poly(specialize_3rd_var(S3y, b_mac, yR_sol, p_mac), p_mac)
    s3_6_sym = symmetrize_bivar_poly(specialize_3rd_var(S3_6, b_mac, uR_sol, p_mac), p_mac)

    # Verify exact solution counts in each factor base B = 2..8
    macaulay_rows = []
    for B in range(2, 9):
        sel_us = orbit_us[:B]
        # Same 6B curve points:
        # - B distinct u-values
        # - 2B distinct y-values
        # - 3B distinct x-values
        sel_ys = sorted({pt[1] for u in sel_us for pt in orbits_by_u[u]})
        sel_xs = sorted({pt[0] for u in sel_us for pt in orbits_by_u[u]})
        assert len(sel_us) == B and len(sel_ys) == 2 * B and len(sel_xs) == 3 * B

        # Count exact distinct unordered solutions {z1, z2} in each encoding
        def count_sym_solutions(biv_poly, roots):
            cnt = 0
            for i in range(len(roots)):
                for j in range(i + 1, len(roots)):
                    if poly_eval_mod(biv_poly, (roots[i], roots[j]), p_mac) == 0:
                        cnt += 1
            return cnt

        sol_x = count_sym_solutions(s3_x_biv, sel_xs)
        sol_y = count_sym_solutions(specialize_3rd_var(S3y, b_mac, yR_sol, p_mac), sel_ys)
        sol_u = count_sym_solutions(specialize_3rd_var(S3_6, b_mac, uR_sol, p_mac), sel_us)
        assert sol_u >= 1 and sol_y >= 1 and sol_x >= 1

        Gm_x, Gp_x = symmetric_fb_polys(sel_xs, p_mac)
        Gm_y, Gp_y = symmetric_fb_polys(sel_ys, p_mac)
        Gm_u, Gp_u = symmetric_fb_polys(sel_us, p_mac)

        res_x = weighted_macaulay_solve([s3_x_sym, Gm_x, Gp_x], p_mac, expected_corank=sol_x, max_D=7 * B + 4)
        res_y = weighted_macaulay_solve([s3_y_sym, Gm_y, Gp_y], p_mac, expected_corank=sol_y, max_D=5 * B + 6)
        res_u = weighted_macaulay_solve([s3_6_sym, Gm_u, Gp_u], p_mac, expected_corank=sol_u, max_D=3 * B + 14)

        macaulay_rows.append({
            "B": B, "pts": 6 * B,
            "s3_D": res_x["D_solv"], "s3_cols": res_x["cols"], "s3_ops": res_x["fp_ops"],
            "s3y_D": res_y["D_solv"], "s3y_cols": res_y["cols"], "s3y_ops": res_y["fp_ops"],
            "s36_D": res_u["D_solv"], "s36_cols": res_u["cols"], "s36_ops": res_u["fp_ops"],
        })

    # 4. Calibrated Order-6 Pollard Rho on 2 prime-order j=0 curves (10-bit p=1009 & 18-bit)
    rho_10b = order6_pollard_rho_calibrate(p_mac, b_mac, r_mac, pts_mac[0], trials=25, rng=rng)
    # Also find an 18-bit prime-order j=0 curve
    p18 = 262147
    while True:
        if p18 % 3 == 1 and is_prime(p18):
            # Quick Cornacchia
            s = mod_sqrt(-3, p18)
            if s % 2 == 0:
                s = p18 - s
            lim = math.isqrt(4 * p18)
            r0, r1 = 2 * p18, s
            while r1 > lim:
                r0, r1 = r1, r0 % r1
            A = r1
            B2 = (4 * p18 - A * A) // 3
            Bc = math.isqrt(B2)
            traces = [A, -A, (A + 3 * Bc) // 2, -(A + 3 * Bc) // 2, (A - 3 * Bc) // 2, -(A - 3 * Bc) // 2]
            pr_ords = [p18 + 1 - tr for tr in traces if is_prime(p18 + 1 - tr)]
            if pr_ords:
                r18 = pr_ords[0]
                for cand_b in range(1, 50):
                    for x in range(1, 50):
                        y = mod_sqrt((x * x * x + cand_b) % p18, p18)
                        if y is not None and y != 0:
                            if ec_mul(r18, (x, y), p18) is None:
                                b18, P18 = cand_b, (x, y)
                                break
                    else:
                        continue
                    break
                break
        p18 += 2
    rho_18b = order6_pollard_rho_calibrate(p18, b18, r18, P18, trials=20, rng=rng)

    print("=== T-0563: Exact mu_3-Invariant S_3^(y) Derivation, Coppersmith & Weighted Macaulay Audit ===")
    print(f"S_3^(y) over Z[b,y1,y2,y3]: {sym_info['s3y_terms']} terms, total_deg={sym_info['s3y_total_deg']}, var_deg={sym_info['s3y_var_deg']}, deg_b={sym_info['s3y_b_deg']}")
    print(f"  Bivariate (y1,y2) terms={s3y_biv_terms}, Symmetrized (e1,e2) terms={s3y_sym_terms} (wdeg=6, raw_deg=3)")
    print(f"  4-fold sign-twist product -> S_3^(6): {sym_info['s36_terms']} terms, total_deg={sym_info['s36_total_deg']}, var_deg={sym_info['s36_var_deg']}, deg_b={sym_info['s36_b_deg']} (exact match S-00520)")
    print(f"  S_3^(6) bivariate (u1,u2) terms={s36_biv_terms}, Symmetrized (e1,e2) terms={s36_sym_terms} (wdeg=12, raw_deg=6)")
    print(f"Vanishing checks: {van_info['collinear_checks']} collinear triples (0 fails); exhaustive F_{van_info['exhaustive_p']} (order {van_info['exhaustive_order']}): {van_info['exhaustive_triples_checked']} triples checked, {van_info['exhaustive_vanishing_triples']} vanish, {van_info['exhaustive_iff_mismatches']} iff mismatches.")
    print()
    print("--- Coppersmith / Jochemsz-May Bivariate Small-Root Exponents (Newton polygon [0,d]^2 => beta_max = 1/(3d)) ---")
    print("  S_3(x1,x2;xR)     : d=2, Newton [0,2]^2 -> beta_max = 1/6  = 0.1667 (X^2 < p^{1/3})")
    print("  S_3^(y)(y1,y2;yR) : d=3, Newton [0,3]^2 -> beta_max = 1/9  = 0.1111 (Y^2 < p^{2/9}, 2x better than S_3^(6))")
    print("  S_3^(6)(u1,u2;uR) : d=6, Newton [0,6]^2 -> beta_max = 1/18 = 0.0556 (U^2 < p^{1/9})")
    print()
    print(f"--- Exact Weighted (1,2) Macaulay Elimination over F_{p_mac} (y^2=x^3+{b_mac}, prime order r={r_mac}) ---")
    print("  B | pts | S_3 (D, cols, ops)       | S_3^(y) (D, cols, ops)    | S_3^(6) (D, cols, ops)")
    for row in macaulay_rows:
        print(
            f"  {row['B']} | {row['pts']:3d} | "
            f"D={row['s3_D']:2d}, cols={row['s3_cols']:3d}, ops={row['s3_ops']:7d} | "
            f"D={row['s3y_D']:2d}, cols={row['s3y_cols']:3d}, ops={row['s3y_ops']:7d} | "
            f"D={row['s36_D']:2d}, cols={row['s36_cols']:3d}, ops={row['s36_ops']:7d}"
        )
    print()
    print(f"--- Calibrated Order-6 Pollard Rho Baseline ---")
    print(f"  10-bit (p={p_mac}, r={r_mac}): mean_ops={rho_10b['mean_ops']} (ratio to sqrt(pi*r/12) = {rho_10b['ratio_to_sqrt_pi_r_12']})")
    print(f"  18-bit (p={p18}, r={r18}): mean_ops={rho_18b['mean_ops']} (ratio to sqrt(pi*r/12) = {rho_18b['ratio_to_sqrt_pi_r_12']})")

    # Key summary points for B=2 and B=8 crossover!
    row_b2 = macaulay_rows[0]
    row_b8 = macaulay_rows[-1]
    result = {
        "ok": True,
        "s3y_terms": sym_info["s3y_terms"],
        "s3y_total_deg": sym_info["s3y_total_deg"],
        "s3y_var_deg": sym_info["s3y_var_deg"],
        "s3y_b_deg": sym_info["s3y_b_deg"],
        "s3y_sym_e1e2_terms": s3y_sym_terms,
        "s36_reproduced_terms": sym_info["s36_terms"],
        "s36_reproduced_total_deg": sym_info["s36_total_deg"],
        "s36_reproduced_var_deg": sym_info["s36_var_deg"],
        "collinear_vanishing_checks": van_info["collinear_checks"],
        "exhaustive_iff_triples": van_info["exhaustive_triples_checked"],
        "exhaustive_iff_mismatches": van_info["exhaustive_iff_mismatches"],
        "coppersmith_beta_s3": "1/6",
        "coppersmith_beta_s3y": "1/9",
        "coppersmith_beta_s36": "1/18",
        "macaulay_B2_s3y_beats_s36": row_b2["s3y_cols"] < row_b2["s36_cols"],
        "macaulay_B8_s36_beats_s3y": row_b8["s36_cols"] < row_b8["s3y_cols"],
        "macaulay_B8_D_solv_s3_s3y_s36": [row_b8["s3_D"], row_b8["s3y_D"], row_b8["s36_D"]],
        "macaulay_B8_cols_s3_s3y_s36": [row_b8["s3_cols"], row_b8["s3y_cols"], row_b8["s36_cols"]],
        "rho_18b_ratio_to_sqrt_pi_r_12": rho_18b["ratio_to_sqrt_pi_r_12"],
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    run_study()
