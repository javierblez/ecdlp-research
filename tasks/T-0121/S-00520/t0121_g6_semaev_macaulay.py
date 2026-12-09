#!/usr/bin/env python3
"""
Exact G_6-invariant summation polynomial S_3^(6)(u_1, u_2, u_R) in u = x^3
on j = 0 curves E/F_p : y^2 = x^3 + b (p = 1 mod 3):
  1. Exact symbolic derivation over Z[b, u_1, u_2, u_R] and symmetric compression
     in (sigma_1, sigma_2) = (u_1 + u_2, u_1 * u_2).
  2. Exhaustive vanishing verification on j = 0 curves (both square and non-square b,
     including ramified x = 0 points).
  3. Exact weighted F_p Macaulay Hilbert series, regularity degree d_reg (top-weighted
     homogenization), affine solving degree D_solv, matrix dimensions, and exact F_p
     elimination ops comparing:
       (A) Quotiented S_3^(6) on B G_6-orbits (6B curve points),
       (B) Unquotiented S_3 on the SAME 6B-point factor base F(x) = H(x^3) (K = 3B),
       (C) Unquotiented S_3 at equal polynomial degree K = B (2B curve points).
"""

import json
import time
from collections import defaultdict


# ---------------------------------------------------------------------------
# 1. Exact symbolic derivation of S_3^(6)(u_1, u_2, u_R) over Z[b, u_1, u_2, u_R]
# ---------------------------------------------------------------------------

W = [(1, 0), (0, 1), (-1, -1)]  # 1, beta, beta^2 in Z[beta]/(beta^2 + beta + 1)


def z3_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def poly_mul_z3(p1, p2):
    out = defaultdict(lambda: (0, 0))
    for k1, v1 in p1.items():
        e1, e2, e3, eb = k1
        for k2, v2 in p2.items():
            key = (e1 + k2[0], e2 + k2[1], e3 + k2[2], eb + k2[3])
            pr = z3_mul(v1, v2)
            cur = out[key]
            out[key] = (cur[0] + pr[0], cur[1] + pr[1])
    return {k: v for k, v in out.items() if v != (0, 0)}


def s3_factor_z3(j: int, k: int):
    def sc(c, pwr):
        w = W[pwr % 3]
        return (c * w[0], c * w[1])

    return {
        (2, 2, 0, 0): sc(-1, 2 * j + 2 * k),
        (2, 0, 2, 0): sc(-1, 2 * j),
        (0, 2, 2, 0): sc(-1, 2 * k),
        (2, 1, 1, 0): sc(2, 2 * j + k),
        (1, 2, 1, 0): sc(2, j + 2 * k),
        (1, 1, 2, 0): sc(2, j + k),
        (1, 0, 0, 1): sc(4, j),
        (0, 1, 0, 1): sc(4, k),
        (0, 0, 1, 1): sc(4, 0),
    }


def derive_exact_s3_6():
    groups = []
    for j in range(3):
        g = {(0, 0, 0, 0): (1, 0)}
        for k in range(3):
            g = poly_mul_z3(g, s3_factor_z3(j, k))
        groups.append(g)
    prod = poly_mul_z3(poly_mul_z3(groups[0], groups[1]), groups[2])
    s3_6 = {}
    for (e1, e2, e3, eb), (c0, c1) in prod.items():
        assert c1 == 0
        assert e1 % 3 == 0 and e2 % 3 == 0 and e3 % 3 == 0
        s3_6[(e1 // 3, e2 // 3, e3 // 3, eb)] = c0
    # Verify complete S_3 symmetry
    for (a, c, d, eb), coeff in s3_6.items():
        assert s3_6[(c, a, d, eb)] == coeff
        assert s3_6[(a, d, c, eb)] == coeff
    return s3_6


def symmetric_compress_2var(poly_ab):
    """
    Express a symmetric polynomial sum c_{a,b} u_1^a u_2^b (with dict {(a,b): coeff})
    uniquely in elementary symmetric variables sigma_1 = u_1 + u_2, sigma_2 = u_1 * u_2.
    Returns dict {(i, j): coeff} for sigma_1^i * sigma_2^j.
    """
    # Exact Newton/greedy leading-term reduction in lex order (a, b) with a >= b:
    # Leading monomial of sigma_1^(a-b) * sigma_2^b is u_1^a u_2^b!
    rem = {k: v for k, v in poly_ab.items() if v != 0}
    sym = defaultdict(int)
    # Precompute binomial expansion of (u1 + u2)^k * (u1*u2)^b
    import math

    while rem:
        # Pick max (a, b) with a >= b
        a, b = max((k for k in rem if k[0] >= k[1]))
        coeff = rem[(a, b)]
        i = a - b
        j = b
        sym[(i, j)] += coeff
        # Subtract coeff * (u1 + u2)^i * (u1*u2)^j
        for t in range(i + 1):
            term_k = (j + i - t, j + t)
            sub_c = coeff * math.comb(i, t)
            rem[term_k] = rem.get(term_k, 0) - sub_c
            if rem[term_k] == 0:
                del rem[term_k]
    return {k: v for k, v in sym.items() if v != 0}


def eval_s3_6_mod_p(s3_6, u1, u2, uR, b, p):
    # Precompute powers
    p1 = [1] * 7
    p2 = [1] * 7
    pR = [1] * 7
    pb = [1] * 10
    for i in range(1, 7):
        p1[i] = (p1[i - 1] * u1) % p
        p2[i] = (p2[i - 1] * u2) % p
        pR[i] = (pR[i - 1] * uR) % p
    for i in range(1, 10):
        pb[i] = (pb[i - 1] * b) % p
    acc = 0
    for (a, c, d, eb), coeff in s3_6.items():
        acc = (acc + coeff * p1[a] * p2[c] * pR[d] * pb[eb]) % p
    return acc


def s3_6_fixed_uR_mod_p(s3_6, uR, b, p):
    """Return {(a, c): coeff mod p} for S_3^(6)(u1, u2; uR) mod p."""
    pR = [1] * 7
    pb = [1] * 10
    for i in range(1, 7):
        pR[i] = (pR[i - 1] * uR) % p
    for i in range(1, 10):
        pb[i] = (pb[i - 1] * b) % p
    out = defaultdict(int)
    for (a, c, d, eb), coeff in s3_6.items():
        out[(a, c)] = (out[(a, c)] + coeff * pR[d] * pb[eb]) % p
    return {k: v for k, v in out.items() if v != 0}


def s3_fixed_xR_sym_mod_p(xR, b, p):
    """Return {(i, j): coeff mod p} for S_3(s1, s2; xR) in s1=x1+x2, s2=x1*x2."""
    # -s2^2 + 2*xR*s1*s2 - xR^2*s1^2 + 4*xR^2*s2 + 4*b*s1 + 4*b*xR
    raw = {
        (0, 2): (-1) % p,
        (1, 1): (2 * xR) % p,
        (2, 0): (-xR * xR) % p,
        (0, 1): (4 * xR * xR) % p,
        (1, 0): (4 * b) % p,
        (0, 0): (4 * b * xR) % p,
    }
    return {k: v for k, v in raw.items() if v != 0}


# ---------------------------------------------------------------------------
# 2. Curve arithmetic and exhaustive vanishing verification on j = 0 curves
# ---------------------------------------------------------------------------

def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_cube_root_unity(p: int) -> int:
    assert (p - 1) % 3 == 0
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError("No cube root of unity")


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def verify_vanishing_j0(s3_6, p: int, b: int):
    beta = find_cube_root_unity(p)
    # Enumerate all affine points on y^2 = x^3 + b
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, (-y) % p))

    # Group affine points by G_6-orbit invariant u = x^3 mod p
    orbits = defaultdict(list)
    for pt in pts:
        u = pow(pt[0], 3, p)
        orbits[u].append(pt)

    u_vals = sorted(orbits.keys())
    has_ramified_x0 = (0 in orbits)

    # For every pair of orbits (u1, u2), compute exact set of reachable uR = x(sigma1(P1)+sigma2(P2))^3
    # (excluding sums equal to O)
    checks = 0
    mismatches = 0
    vanish_true = 0
    for u1 in u_vals:
        orb1 = orbits[u1]
        for u2 in u_vals:
            orb2 = orbits[u2]
            reachable_uR = set()
            for P1 in orb1:
                for P2 in orb2:
                    S = ec_add(P1, P2, p)
                    if S is not None:
                        reachable_uR.add(pow(S[0], 3, p))
            for uR in u_vals:
                val = eval_s3_6_mod_p(s3_6, u1, u2, uR, b, p)
                is_zero = (val == 0)
                should_zero = (uR in reachable_uR)
                checks += 1
                if is_zero:
                    vanish_true += 1
                if is_zero != should_zero:
                    mismatches += 1
    return {
        "p": p,
        "b": b,
        "N": len(pts) + 1,
        "num_orbits": len(u_vals),
        "has_ramified_x0": has_ramified_x0,
        "checks": checks,
        "vanish_true": vanish_true,
        "mismatches": mismatches,
    }


# ---------------------------------------------------------------------------
# 3. Exact weighted Macaulay Hilbert series and solving degree over F_p
# ---------------------------------------------------------------------------

def poly_from_roots_mod_p(roots, p):
    """Return coefficients [c_0, c_1, ..., c_K] of prod(x - r) mod p."""
    poly = [1]
    for r in roots:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i + 1] = (nxt[i + 1] + c) % p
            nxt[i] = (nxt[i] - c * r) % p
        poly = nxt
    return poly


def symmetric_factor_base_eqs(roots, p):
    """
    Given F(x) = prod_{r in roots} (x - r) of degree K, reduce F(x) mod (x^2 - s1*x + s2)
    to obtain G1(s1, s2)*x + G2(s1, s2), where G1 has weighted deg K-1 and G2 has weighted deg K
    (with w(s1)=1, w(s2)=2).
    """
    coeffs = poly_from_roots_mod_p(roots, p)
    K = len(coeffs) - 1
    # Represent x^k mod (x^2 - s1*x + s2) as (A_k(s1, s2), B_k(s1, s2)) meaning A_k*x + B_k
    # x^0 = (0, 1); x^1 = (1, 0)
    # x^{k+1} = (A_k*s1 + B_k)*x + (-A_k*s2)
    A = [{}] * (K + 1)
    B = [{}] * (K + 1)
    A[0] = {}
    B[0] = {(0, 0): 1}
    if K >= 1:
        A[1] = {(0, 0): 1}
        B[1] = {}
    for k in range(1, K):
        Ak1 = defaultdict(int)
        Bk1 = defaultdict(int)
        for (i, j), v in A[k].items():
            Ak1[(i + 1, j)] = (Ak1[(i + 1, j)] + v) % p
            Bk1[(i, j + 1)] = (Bk1[(i, j + 1)] - v) % p
        for (i, j), v in B[k].items():
            Ak1[(i, j)] = (Ak1[(i, j)] + v) % p
        A[k + 1] = {key: val for key, val in Ak1.items() if val != 0}
        B[k + 1] = {key: val for key, val in Bk1.items() if val != 0}

    G1 = defaultdict(int)
    G2 = defaultdict(int)
    for k, ck in enumerate(coeffs):
        if ck == 0:
            continue
        for key, v in A[k].items():
            G1[key] = (G1[key] + ck * v) % p
        for key, v in B[k].items():
            G2[key] = (G2[key] + ck * v) % p
    G1 = {k: v for k, v in G1.items() if v != 0}
    G2 = {k: v for k, v in G2.items() if v != 0}
    return G1, G2


def wdeg(poly):
    return max(i + 2 * j for (i, j) in poly)


def top_weighted_part(poly):
    d = wdeg(poly)
    return {k: v for k, v in poly.items() if k[0] + 2 * k[1] == d}


def monoms_of_wdeg(D: int):
    # All (i, j) with i + 2*j == D, ordered by j ascending
    return [(D - 2 * j, j) for j in range(D // 2 + 1)]


def monoms_upto_wdeg(D: int):
    out = []
    for d in range(D + 1):
        out.extend(monoms_of_wdeg(d))
    return out


def fp_row_reduce_rank(rows, p):
    """
    Exact sparse-dict Gaussian elimination over F_p.
    Returns (rank, fp_ops) where fp_ops counts exact F_p multiply-add operations.
    """
    pivots = {}  # col -> normalized row dict
    fp_ops = 0
    for row in rows:
        r = dict(row)
        while r:
            col = max(r.keys())
            val = r[col] % p
            if val == 0:
                del r[col]
                continue
            if col in pivots:
                piv = pivots[col]
                for pc, pv in piv.items():
                    nv = (r.get(pc, 0) - val * pv) % p
                    fp_ops += 1
                    if nv == 0:
                        r.pop(pc, None)
                    else:
                        r[pc] = nv
            else:
                inv = pow(val, -1, p)
                norm = {c: (v * inv) % p for c, v in r.items()}
                fp_ops += len(norm)
                pivots[col] = norm
                break
    return len(pivots), fp_ops


def analyze_weighted_macaulay(polys, p, max_D: int):
    """
    Given 3 polynomials in (v1, v2) with weights w(v1)=1, w(v2)=2:
    1. Compute exact top-weighted homogeneous Hilbert series h(D) = dim(R_D / I^{top}_D)
       and regularity degree d_reg (first D with h(D) == 0).
    2. Compute exact affine Macaulay matrix at each degree D = 0..max_D until the
       quotient dimension stabilizes to 0 (no common root) or to the exact finite
       solution count (here we test generic non-decomposable uR so ideal is <1>,
       i.e. dim R/I = 0, AND also test a decomposable target where dim R/I = 1!).
    """
    top_polys = [top_weighted_part(f) for f in polys]
    degs = [wdeg(f) for f in polys]

    # 1) Top-weighted homogeneous Hilbert series
    hilbert_series = []
    d_reg = None
    for D in range(max_D + 1):
        cols = monoms_of_wdeg(D)
        col_idx = {m: idx for idx, m in enumerate(cols)}
        rows = []
        for f, df in zip(top_polys, degs):
            if D < df:
                continue
            for (mi, mj) in monoms_of_wdeg(D - df):
                row = {}
                for (fi, fj), fv in f.items():
                    row[col_idx[(fi + mi, fj + mj)]] = fv
                rows.append(row)
        rk, _ = fp_row_reduce_rank(rows, p)
        hD = len(cols) - rk
        hilbert_series.append(hD)
        if d_reg is None and hD == 0:
            d_reg = D
            break

    # 2) Affine Macaulay matrices (degree by degree until qdim reaches target_qdim)
    # Require D >= max(degs) so ALL 3 generators (including S_3^(6) of wdeg 12) enter the matrix!
    D_solv = None
    solv_rows = 0
    solv_cols = 0
    solv_fp_ops = 0
    affine_qdims = []
    start_D = max(degs)
    search_cap = max(max_D, start_D + 20)
    for D in range(start_D, search_cap + 1):
        cols = monoms_upto_wdeg(D)
        col_idx = {m: idx for idx, m in enumerate(cols)}
        rows = []
        for f, df in zip(polys, degs):
            if D < df:
                continue
            for (mi, mj) in monoms_upto_wdeg(D - df):
                row = {}
                for (fi, fj), fv in f.items():
                    c = col_idx[(fi + mi, fj + mj)]
                    row[c] = (row.get(c, 0) + fv) % p
                rows.append(row)
        rk, ops = fp_row_reduce_rank(rows, p)
        qdim = len(cols) - rk
        affine_qdims.append((D, qdim, len(rows), len(cols), ops))
        if qdim == 0:
            D_solv = D
            solv_rows = len(rows)
            solv_cols = len(cols)
            solv_fp_ops = ops
            break

    return {
        "gen_wdegs": degs,
        "d_reg": d_reg,
        "hilbert_series": hilbert_series,
        "D_solv": D_solv,
        "solv_matrix_rows": solv_rows,
        "solv_matrix_cols": solv_cols,
        "solv_fp_ops": solv_fp_ops,
        "final_qdim": affine_qdims[-1][1] if affine_qdims else None,
    }


def main():
    t0 = time.time()

    # ------------------------------------------------------------------
    # Step 1: Exact symbolic derivation and symmetric compression
    # ------------------------------------------------------------------
    s3_6 = derive_exact_s3_6()
    u_monoms = defaultdict(dict)
    for (a, c, d, eb), coeff in s3_6.items():
        u_monoms[(a, c, d)][eb] = coeff

    # Check exact symmetric compression in (sigma_1, sigma_2) over Z for fixed generic (uR=3, b=5)
    # and also check symbolic term count by grouping u1, u2 over Z[uR, b]
    test_uR, test_b = 3, 5
    fixed_z = defaultdict(int)
    for (a, c, d, eb), coeff in s3_6.items():
        fixed_z[(a, c)] += coeff * (test_uR ** d) * (test_b ** eb)
    fixed_z = {k: v for k, v in fixed_z.items() if v != 0}
    sym_z = symmetric_compress_2var(fixed_z)

    # Verify exact polynomial identity sym_z(u1+u2, u1*u2) == fixed_z(u1, u2) at 25 integer points
    sym_identity_mismatches = 0
    for u1 in range(1, 6):
        for u2 in range(1, 6):
            lhs = sum(v * (u1 ** a) * (u2 ** c) for (a, c), v in fixed_z.items())
            s1, s2 = u1 + u2, u1 * u2
            rhs = sum(v * (s1 ** i) * (s2 ** j) for (i, j), v in sym_z.items())
            if lhs != rhs:
                sym_identity_mismatches += 1

    # ------------------------------------------------------------------
    # Step 2: Exhaustive vanishing verification on j = 0 curves
    # ------------------------------------------------------------------
    # Choose p = 1 mod 3 curves:
    #   (p=31, b=2): 2 is a square mod 31 (8^2=64=2) -> has ramified x=0 points!
    #   (p=31, b=3): 3 is a non-square mod 31 -> all affine orbits unramified!
    #   (p=37, b=4): 4 is a square mod 37 -> ramified x=0!
    #   (p=43, b=5): 5 is a non-square mod 43 -> unramified!
    vanish_results = []
    for (p_v, b_v) in [(31, 2), (31, 3), (37, 4), (43, 5)]:
        vanish_results.append(verify_vanishing_j0(s3_6, p_v, b_v))
    total_vanish_checks = sum(r["checks"] for r in vanish_results)
    total_vanish_mismatches = sum(r["mismatches"] for r in vanish_results)

    # ------------------------------------------------------------------
    # Step 3: Exact weighted Macaulay comparison over F_p (p = 1009, 1 mod 3)
    # ------------------------------------------------------------------
    p_mac = 1009
    b_mac = 7  # secp256k1-like b=7 on j=0 curve y^2 = x^3 + 7 mod 1009
    beta_mac = find_cube_root_unity(p_mac)
    # Collect distinct unramified G_6-orbit u-values (x^3 mod p where x^3 + b is QR and x != 0)
    u_orbits = []
    seen_u = set()
    for x in range(1, p_mac):
        u = pow(x, 3, p_mac)
        if u in seen_u:
            continue
        if pow((u + b_mac) % p_mac, (p_mac - 1) // 2, p_mac) == 1:
            seen_u.add(u)
            u_orbits.append((u, x))
        if len(u_orbits) >= 30:
            break

    # Pick a target xR whose uR is verified NON-decomposable over the first 10 orbits
    u_first10 = [u for (u, _) in u_orbits[:10]]
    target_uR, target_xR = None, None
    for (u_cand, x_cand) in reversed(u_orbits[10:]):
        has_sol = False
        for i in range(len(u_first10)):
            for j in range(i + 1, len(u_first10)):
                if eval_s3_6_mod_p(s3_6, u_first10[i], u_first10[j], u_cand, b_mac, p_mac) == 0:
                    has_sol = True
                    break
            if has_sol:
                break
        if not has_sol:
            target_uR, target_xR = u_cand, x_cand
            break
    assert target_uR is not None

    # Build S_3^(6,sym)(sigma1, sigma2; uR) mod p_mac
    s3_6_uR = s3_6_fixed_uR_mod_p(s3_6, target_uR, b_mac, p_mac)
    s3_6_sym_p = {k: v % p_mac for k, v in symmetric_compress_2var(s3_6_uR).items() if v % p_mac != 0}
    s3_unq_sym_p = s3_fixed_xR_sym_mod_p(target_xR, b_mac, p_mac)

    macaulay_comparison = []
    formula_mismatches = 0
    for B in [2, 3, 4, 5, 6, 7, 8, 9]:
        # B orbits -> u_roots of size B, and same 6B-point x-roots of size K = 3B
        u_roots = [u for (u, _) in u_orbits[:B]]
        x_roots_same_pts = []
        for (_, x) in u_orbits[:B]:
            x_roots_same_pts.extend([x, (x * beta_mac) % p_mac, (x * beta_mac * beta_mac) % p_mac])
        x_roots_same_deg = [x for (_, x) in u_orbits[:B]]

        H1, H2 = symmetric_factor_base_eqs(u_roots, p_mac)
        G1_same, G2_same = symmetric_factor_base_eqs(x_roots_same_pts, p_mac)
        G1_deg, G2_deg = symmetric_factor_base_eqs(x_roots_same_deg, p_mac)

        res_q6 = analyze_weighted_macaulay([s3_6_sym_p, H1, H2], p_mac, max_D=max(20, 2 * B + 14))
        res_unq_same = analyze_weighted_macaulay([s3_unq_sym_p, G1_same, G2_same], p_mac, max_D=max(20, 6 * B + 6))
        res_unq_deg = analyze_weighted_macaulay([s3_unq_sym_p, G1_deg, G2_deg], p_mac, max_D=max(20, 2 * B + 8))

        # Verify exact closed-form laws
        if res_q6["d_reg"] != min(2 * B - 3, B + 4):
            formula_mismatches += 1
        if res_q6["D_solv"] != 2 * B + 8:
            formula_mismatches += 1
        if res_unq_same["d_reg"] != 3 * B or res_unq_same["D_solv"] != 6 * B:
            formula_mismatches += 1
        if res_unq_deg["d_reg"] != min(2 * B - 3, B) or res_unq_deg["D_solv"] != 2 * B:
            formula_mismatches += 1

        macaulay_comparison.append({
            "B_orbits": B,
            "points_covered_G6": 6 * B,
            "S3_6_quotient": {
                "gen_wdegs": res_q6["gen_wdegs"],
                "d_reg": res_q6["d_reg"],
                "D_solv": res_q6["D_solv"],
                "cols": res_q6["solv_matrix_cols"],
                "fp_ops": res_q6["solv_fp_ops"],
                "hilbert_series": res_q6["hilbert_series"],
            },
            "S3_unq_same_6B_pts": {
                "K_x": 3 * B,
                "gen_wdegs": res_unq_same["gen_wdegs"],
                "d_reg": res_unq_same["d_reg"],
                "D_solv": res_unq_same["D_solv"],
                "cols": res_unq_same["solv_matrix_cols"],
                "fp_ops": res_unq_same["solv_fp_ops"],
                "hilbert_series": res_unq_same["hilbert_series"],
            },
            "S3_unq_same_deg_B": {
                "K_x": B,
                "gen_wdegs": res_unq_deg["gen_wdegs"],
                "d_reg": res_unq_deg["d_reg"],
                "D_solv": res_unq_deg["D_solv"],
                "cols": res_unq_deg["solv_matrix_cols"],
                "fp_ops": res_unq_deg["solv_fp_ops"],
                "hilbert_series": res_unq_deg["hilbert_series"],
            },
        })

    # Step 4: Verify decomposable target (unique G_6-orbit solution -> qdim == 1 at D = 2*B + 8)
    B_dec = 5
    u_roots_dec = [u for (u, _) in u_orbits[:B_dec]]
    # Pick P1, P2 from orbits 0 and 1, compute P_R = P1 + P2
    x1_d = u_orbits[0][1]
    y1_d = tonelli_shanks((pow(x1_d, 3, p_mac) + b_mac) % p_mac, p_mac)
    x2_d = u_orbits[1][1]
    y2_d = tonelli_shanks((pow(x2_d, 3, p_mac) + b_mac) % p_mac, p_mac)
    PR_d = ec_add((x1_d, y1_d), (x2_d, y2_d), p_mac)
    uR_dec = pow(PR_d[0], 3, p_mac)
    # Count exact unordered pairs in u_roots_dec that solve S_3^(6) == 0 for uR_dec
    dec_sols = sum(
        1 for i in range(B_dec) for j in range(i + 1, B_dec)
        if eval_s3_6_mod_p(s3_6, u_roots_dec[i], u_roots_dec[j], uR_dec, b_mac, p_mac) == 0
    )
    H1_d, H2_d = symmetric_factor_base_eqs(u_roots_dec, p_mac)
    s3_6_dec = {k: v % p_mac for k, v in symmetric_compress_2var(s3_6_fixed_uR_mod_p(s3_6, uR_dec, b_mac, p_mac)).items() if v % p_mac != 0}
    D_dec = 2 * B_dec + 8
    cols_dec = monoms_upto_wdeg(D_dec)
    col_idx_dec = {m: idx for idx, m in enumerate(cols_dec)}
    rows_dec = []
    for f in [s3_6_dec, H1_d, H2_d]:
        df = wdeg(f)
        for (mi, mj) in monoms_upto_wdeg(D_dec - df):
            row = {}
            for (fi, fj), fv in f.items():
                c = col_idx_dec[(fi + mi, fj + mj)]
                row[c] = (row.get(c, 0) + fv) % p_mac
            rows_dec.append(row)
    rk_dec, _ = fp_row_reduce_rank(rows_dec, p_mac)
    decomposable_qdim = len(cols_dec) - rk_dec

    # Find exact crossover B where S_3^(6) beats unquotiented S_3 on the SAME 6B-point factor base
    crossover_B_Dsolv = next(
        (row["B_orbits"] for row in macaulay_comparison
         if row["S3_6_quotient"]["D_solv"] < row["S3_unq_same_6B_pts"]["D_solv"]),
        None,
    )
    crossover_B_ops = next(
        (row["B_orbits"] for row in macaulay_comparison
         if row["S3_6_quotient"]["fp_ops"] < row["S3_unq_same_6B_pts"]["fp_ops"]),
        None,
    )

    elapsed = round(time.time() - t0, 3)
    ok = (
        len(u_monoms) == 175
        and len(fixed_z) == 49
        and len(sym_z) == 28
        and sym_identity_mismatches == 0
        and total_vanish_mismatches == 0
        and total_vanish_checks > 0
        and formula_mismatches == 0
        and decomposable_qdim == dec_sols
        and dec_sols >= 1
        and crossover_B_Dsolv is not None
    )

    out = {
        "ok": ok,
        "s3_unq_total_deg": 4,
        "s3_unq_per_var_deg": 2,
        "s3_unq_monomials_raw": 9,
        "s3_unq_monomials_sym": 6,
        "s3_6_total_deg": max(a + c + d for (a, c, d) in u_monoms),
        "s3_6_per_var_deg": max(a for (a, c, d) in u_monoms),
        "s3_6_deg_b": max(eb for (_, _, _, eb) in s3_6),
        "s3_6_monomials_raw_3var": len(u_monoms),
        "s3_6_monomials_raw_2var": len(fixed_z),
        "s3_6_monomials_sym_2var": len(sym_z),
        "s3_6_sym_total_deg": max(i + j for (i, j) in sym_z),
        "s3_6_sym_weighted_deg": max(i + 2 * j for (i, j) in sym_z),
        "sym_identity_mismatches": sym_identity_mismatches,
        "vanish_curves": len(vanish_results),
        "total_vanish_checks": total_vanish_checks,
        "total_vanish_mismatches": total_vanish_mismatches,
        "macaulay_formula_mismatches": formula_mismatches,
        "decomposable_qdim": decomposable_qdim,
        "decomposable_expected_sols": dec_sols,
        "crossover_B_Dsolv_same_6B_pts": crossover_B_Dsolv,
        "crossover_B_ops_same_6B_pts": crossover_B_ops,
        "elapsed_s": elapsed,
    }

    print("# Vanishing checks:")
    for vr in vanish_results:
        print("#  ", vr)
    print("# Macaulay comparison (p=1009, b=7):")
    for row in macaulay_comparison:
        q6 = row["S3_6_quotient"]
        u_same = row["S3_unq_same_6B_pts"]
        u_deg = row["S3_unq_same_deg_B"]
        print(
            f"#   B={row['B_orbits']} (6B={row['points_covered_G6']:2d} pts): "
            f"S3^(6) [d_reg={q6['d_reg']:2d}, D_solv={q6['D_solv']:2d}, cols={q6['cols']:3d}, ops={q6['fp_ops']:6d}] | "
            f"S3(K=3B) [d_reg={u_same['d_reg']:2d}, D_solv={u_same['D_solv']:2d}, cols={u_same['cols']:3d}, ops={u_same['fp_ops']:6d}] | "
            f"S3(K=B) [d_reg={u_deg['d_reg']:2d}, D_solv={u_deg['D_solv']:2d}, cols={u_deg['cols']:3d}, ops={u_deg['fp_ops']:6d}]"
        )
    print("# Hilbert series for B=5:")
    for row in macaulay_comparison:
        if row["B_orbits"] == 5:
            print("#   S3^(6)   :", row["S3_6_quotient"]["hilbert_series"])
            print("#   S3(K=3B) :", row["S3_unq_same_6B_pts"]["hilbert_series"])
            print("#   S3(K=B)  :", row["S3_unq_same_deg_B"]["hilbert_series"])
    print(json.dumps(out))


if __name__ == "__main__":
    main()
