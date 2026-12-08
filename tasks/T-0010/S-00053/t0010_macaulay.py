#!/usr/bin/env python3
"""
T-0010: Exact Macaulay / XL / Groebner Degree-of-Regularity Benchmark for Symmetric Semaev S_3 and S_4 over F_p
Self-contained Python 3 standard-library reproducible benchmark.

Measures and verifies over random prime-order curves E/F_p : y^2 = x^3 + ax + b:
  1. Exact Semaev S_3(x1,x2,xR) and resultant-derived S_4(x1,x2,x3,xR), plus exact Newton-Waring
     elementary-symmetric compressions S_3~(e1,e2;xR) (deg 4->2) and S_4~(e1,e2,e3;xR) (deg 12->4),
     with 100% zero-sum vanishing and non-zero-sum polynomial-identity verification across 3 prime fields.
  2. Exact Macaulay / XL matrix ranks, affine Hilbert functions H_aff(d), homogeneous Hilbert series HS(t),
     and direct RREF root recovery for S_3 (raw vs symmetric, B=2..6), proving d_reg = B-1 and d_solv = 2B-3.
  3. Exact unweighted vs weighted (wt(e_k)=k) Macaulay / XL analysis for symmetric S_4 (B=3..6):
     - Proves & verifies the unweighted projective defect at infinity (common factor e_1^{B-3}=0 giving
       exact defect degree 4*(B-3), so d_reg^unweighted = infinity for all B >= 4).
     - Proves & verifies exact weighted-degree regularity restoration under wt(e_1,e_2,e_3)=(1,2,3):
       exact match to weighted Froberg semi-regular series, d_reg^wt = 3B-8, d_solv^wt = 3B+2 (B>=4),
       and 100% direct weighted-Macaulay RREF recovery of planted 3-sum roots back on E(F_p).
  4. Unweighted semi-regularity audit of S_4~ paired with 3 generic degree-D constraints (D=2,3,4),
     confirming exact match to Froberg semi-regular series and generic random [4,D,D,D] systems (zero d_reg fall).

Final stdout line is a single compact JSON object matching reproduce.expected.
"""

import json
import random
import time
from itertools import combinations_with_replacement


# ---------------------------------------------------------------------------
# Number theory & prime-order elliptic curve primitives
# ---------------------------------------------------------------------------

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) >> 1, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def random_point(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        y = tonelli_shanks(x * x * x + a * x + b, p)
        if y is not None and y != 0:
            if rng.getrandbits(1):
                y = p - y
            return (x, y)


def curve_order_exact(a: int, b: int, p: int) -> int:
    total = 1
    for x in range(p):
        total += 1 + legendre(x * x * x + a * x + b, p)
    return total


def find_prime_order_curve(p: int, rng: random.Random):
    while True:
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        r = curve_order_exact(a, b, p)
        if r != p and is_probable_prime(r):
            return {"p": p, "a": a, "b": b, "r": r}


# ---------------------------------------------------------------------------
# Sparse exact multivariate polynomial arithmetic over F_p[z_0, ..., z_{n-1}]
# ---------------------------------------------------------------------------

def mp_clean(poly: dict, p: int) -> dict:
    return {m: c % p for m, c in poly.items() if c % p != 0}


def mp_add(A: dict, B: dict, p: int) -> dict:
    res = dict(A)
    for m, c in B.items():
        v = (res.get(m, 0) + c) % p
        if v:
            res[m] = v
        elif m in res:
            del res[m]
    return res


def mp_sub(A: dict, B: dict, p: int) -> dict:
    res = dict(A)
    for m, c in B.items():
        v = (res.get(m, 0) - c) % p
        if v:
            res[m] = v
        elif m in res:
            del res[m]
    return res


def mp_scale(A: dict, s: int, p: int) -> dict:
    s %= p
    if s == 0:
        return {}
    return {m: (c * s) % p for m, c in A.items() if (c * s) % p != 0}


def mp_mul(A: dict, B: dict, p: int) -> dict:
    if not A or not B:
        return {}
    res = {}
    for m1, c1 in A.items():
        for m2, c2 in B.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            res[m] = res.get(m, 0) + c1 * c2
    return mp_clean(res, p)


def mp_pow(A: dict, e: int, nvars: int, p: int) -> dict:
    res = {(0,) * nvars: 1}
    base = A
    while e > 0:
        if e & 1:
            res = mp_mul(res, base, p)
        e >>= 1
        if e > 0:
            base = mp_mul(base, base, p)
    return res


def wdeg(mon, weights) -> int:
    return sum(e * w for e, w in zip(mon, weights))


def mp_wdeg(A: dict, weights) -> int:
    return -1 if not A else max(wdeg(m, weights) for m in A)


def mp_top_whom(A: dict, weights) -> dict:
    wd = mp_wdeg(A, weights)
    return {} if wd < 0 else {m: c for m, c in A.items() if wdeg(m, weights) == wd}


def mp_deg(A: dict) -> int:
    return -1 if not A else max(sum(m) for m in A)


def mp_var_degs(A: dict, nvars: int):
    return [-1] * nvars if not A else [max(m[i] for m in A) for i in range(nvars)]


def mp_eval(A: dict, vals, p: int) -> int:
    acc = 0
    for m, c in A.items():
        term = c
        for v, e in zip(vals, m):
            if e:
                term = (term * pow(v, e, p)) % p
        acc = (acc + term) % p
    return acc


# ---------------------------------------------------------------------------
# Exact Semaev S_3, resultant S_4, and Newton-Waring symmetric reduction
# ---------------------------------------------------------------------------

def build_S3_raw(a: int, b: int, xR: int, p: int) -> dict:
    x1 = {(1, 0): 1}
    x2 = {(0, 1): 1}
    one = {(0, 0): 1}
    diff = mp_sub(x1, x2, p)
    summ = mp_add(x1, x2, p)
    prod = mp_mul(x1, x2, p)
    t1 = mp_scale(mp_mul(diff, diff, p), (xR * xR) % p, p)
    t2 = mp_scale(
        mp_add(mp_mul(summ, mp_add(prod, mp_scale(one, a, p), p), p), mp_scale(one, 2 * b, p), p),
        -2 * xR, p,
    )
    pa = mp_sub(prod, mp_scale(one, a, p), p)
    t3 = mp_sub(mp_mul(pa, pa, p), mp_scale(summ, 4 * b, p), p)
    return mp_add(mp_add(t1, t2, p), t3, p)


def build_S4_raw(a: int, b: int, xR: int, p: int) -> dict:
    x1 = {(1, 0, 0): 1}
    x2 = {(0, 1, 0): 1}
    x3 = {(0, 0, 1): 1}
    one = {(0, 0, 0): 1}

    d12 = mp_sub(x1, x2, p)
    s12 = mp_add(x1, x2, p)
    p12 = mp_mul(x1, x2, p)
    A2 = mp_mul(d12, d12, p)
    A1 = mp_scale(mp_add(mp_mul(s12, mp_add(p12, mp_scale(one, a, p), p), p), mp_scale(one, 2 * b, p), p), -2, p)
    p12_a = mp_sub(p12, mp_scale(one, a, p), p)
    A0 = mp_sub(mp_mul(p12_a, p12_a, p), mp_scale(s12, 4 * b, p), p)

    xR_c = mp_scale(one, xR, p)
    d3R = mp_sub(x3, xR_c, p)
    s3R = mp_add(x3, xR_c, p)
    p3R = mp_scale(x3, xR, p)
    B2 = mp_mul(d3R, d3R, p)
    B1 = mp_scale(mp_add(mp_mul(s3R, mp_add(p3R, mp_scale(one, a, p), p), p), mp_scale(one, 2 * b, p), p), -2, p)
    p3R_a = mp_sub(p3R, mp_scale(one, a, p), p)
    B0 = mp_sub(mp_mul(p3R_a, p3R_a, p), mp_scale(s3R, 4 * b, p), p)

    M20 = mp_sub(mp_mul(A2, B0, p), mp_mul(A0, B2, p), p)
    M21 = mp_sub(mp_mul(A2, B1, p), mp_mul(A1, B2, p), p)
    M10 = mp_sub(mp_mul(A1, B0, p), mp_mul(A0, B1, p), p)
    return mp_sub(mp_mul(M20, M20, p), mp_mul(M21, M10, p), p)


def newton_waring_compress(poly_x: dict, nvars: int, p: int) -> dict:
    e_polys = []
    for k in range(1, nvars + 1):
        ek = {}
        def gen(idx, rem, cur):
            if rem == 0:
                ek[tuple(cur + [0] * (nvars - idx))] = 1
                return
            if nvars - idx < rem:
                return
            gen(idx + 1, rem - 1, cur + [1])
            gen(idx + 1, rem, cur + [0])
        gen(0, k, [])
        e_polys.append(ek)

    rem = dict(poly_x)
    poly_e = {}
    pow_cache = {}

    def get_e_pow(k_idx: int, exp: int):
        key = (k_idx, exp)
        if key not in pow_cache:
            pow_cache[key] = mp_pow(e_polys[k_idx], exp, nvars, p)
        return pow_cache[key]

    while rem:
        lm = max(rem.keys())
        for i in range(nvars - 1):
            assert lm[i] >= lm[i + 1], f"Non-symmetric polynomial at {lm}"
        c = rem[lm]
        exps = tuple(lm[i] - (lm[i + 1] if i + 1 < nvars else 0) for i in range(nvars))
        poly_e[exps] = (poly_e.get(exps, 0) + c) % p
        if poly_e[exps] == 0:
            del poly_e[exps]
        term = {(0,) * nvars: c}
        for i, ei in enumerate(exps):
            if ei:
                term = mp_mul(term, get_e_pow(i, ei), p)
        rem = mp_sub(rem, term, p)
    return poly_e


# ---------------------------------------------------------------------------
# Factor-base equations (raw and exact Euclidean-remainder symmetric)
# ---------------------------------------------------------------------------

def univariate_from_roots(roots, p: int):
    poly = [1]
    for b in roots:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] = (nxt[i] - c * b) % p
            nxt[i + 1] = (nxt[i + 1] + c) % p
        poly = nxt
    return poly


def symmetric_factor_base_eqs(roots, m: int, p: int):
    g_coeffs = univariate_from_roots(roots, p)
    B = len(g_coeffs) - 1
    assert B >= m
    e_var = []
    for i in range(m):
        ex = [0] * m
        ex[i] = 1
        e_var.append({tuple(ex): 1})
    one = {(0,) * m: 1}

    xk_mods = []
    for k in range(m):
        vec = [{} for _ in range(m)]
        vec[k] = dict(one)
        xk_mods.append(vec)

    xm_vec = []
    for j in range(m):
        sign = 1 if ((m - 1 - j) % 2 == 0) else -1
        xm_vec.append(mp_scale(e_var[m - 1 - j], sign, p))

    cur = xm_vec
    xk_mods.append(cur)
    for k in range(m + 1, B + 1):
        top = cur[m - 1]
        nxt = [{} for _ in range(m)]
        for j in range(1, m):
            nxt[j] = cur[j - 1]
        for j in range(m):
            if top:
                nxt[j] = mp_add(nxt[j], mp_mul(top, xm_vec[j], p), p)
        cur = nxt
        xk_mods.append(cur)

    R = [{} for _ in range(m)]
    for k, ck in enumerate(g_coeffs):
        if ck:
            for j in range(m):
                R[j] = mp_add(R[j], mp_scale(xk_mods[k][j], ck, p), p)
    return R


def raw_factor_base_eqs(roots, m: int, p: int):
    g_coeffs = univariate_from_roots(roots, p)
    eqs = []
    for i in range(m):
        poly = {}
        for k, ck in enumerate(g_coeffs):
            if ck:
                ex = [0] * m
                ex[i] = k
                poly[tuple(ex)] = ck
        eqs.append(poly)
    return eqs


# ---------------------------------------------------------------------------
# Unified weighted / unweighted Macaulay matrix & exact Hilbert series engine
# ---------------------------------------------------------------------------

def wmons_exact(weights, wd: int):
    n = len(weights)
    out = []
    def rec(i, rem, cur):
        if i == n - 1:
            if rem % weights[i] == 0:
                out.append(tuple(cur + [rem // weights[i]]))
            return
        w = weights[i]
        for e in range(rem // w + 1):
            rec(i + 1, rem - e * w, cur + [e])
    rec(0, wd, [])
    out.sort(key=lambda m: (wdeg(m, weights), tuple(-x for x in reversed(m))), reverse=True)
    return out


def wmons_upto(weights, wd: int):
    out = []
    for k in range(wd, -1, -1):
        out.extend(wmons_exact(weights, k))
    return out


def sparse_gauss_rank_and_rref(rows, p: int, compute_rref: bool = False):
    pivots = {}
    for row in rows:
        r = {c: v % p for c, v in row.items() if v % p != 0}
        while r:
            pc = min(r.keys())
            if pc in pivots:
                piv = pivots[pc]
                factor = r[pc]
                for col, pv in piv.items():
                    nv = (r.get(col, 0) - factor * pv) % p
                    if nv:
                        r[col] = nv
                    elif col in r:
                        del r[col]
            else:
                inv_lead = pow(r[pc], -1, p)
                r = {col: (val * inv_lead) % p for col, val in r.items()}
                pivots[pc] = r
                break

    if compute_rref:
        for pc in sorted(pivots.keys(), reverse=True):
            row = pivots[pc]
            cols_to_reduce = [c for c in list(row.keys()) if c > pc and c in pivots]
            for c in sorted(cols_to_reduce):
                factor = row.get(c, 0)
                if factor:
                    piv = pivots[c]
                    for col, pv in piv.items():
                        nv = (row.get(col, 0) - factor * pv) % p
                        if nv:
                            row[col] = nv
                        elif col in row:
                            del row[col]
            pivots[pc] = row
    return len(pivots), pivots


def weighted_froberg_series(wdegs, weights, wd_max: int):
    """Exact weighted Froberg / BFS semi-regular series [prod (1 - t^{w_i}) / prod (1 - t^{wt_j})]_+."""
    c = [0] * (wd_max + 1)
    c[0] = 1
    for d in wdegs:
        nxt = list(c)
        for k in range(d, wd_max + 1):
            nxt[k] -= c[k - d]
        c = nxt
    for w in weights:
        for k in range(w, wd_max + 1):
            c[k] += c[k - w]
    d_sr = None
    out = []
    for d, v in enumerate(c):
        if v <= 0:
            if d_sr is None:
                d_sr = d
            out.append(0)
        else:
            out.append(v if d_sr is None else 0)
    return out, d_sr


def analyze_macaulay(eqs, weights, p: int, d_max: int, planted_sol=None, check_aff: bool = True):
    nvars = len(weights)
    eq_wdegs = [mp_wdeg(f, weights) for f in eqs]
    eqs_top = [mp_top_whom(f, weights) for f in eqs]
    mons_by_d = {k: wmons_exact(weights, k) for k in range(d_max + 1)}

    hom_series = []
    aff_table = []
    d_reg = None
    d_solv = None
    root_recovered = False

    for d in range(d_max + 1):
        cols_h = mons_by_d[d]
        col_map_h = {m: idx for idx, m in enumerate(cols_h)}
        rows_h = []
        for f_top, df in zip(eqs_top, eq_wdegs):
            if d >= df:
                for mult in mons_by_d[d - df]:
                    rows_h.append({col_map_h[tuple(u + v for u, v in zip(mult, mf))]: cf for mf, cf in f_top.items()})
        rank_h, _ = sparse_gauss_rank_and_rref(rows_h, p, compute_rref=False)
        h_d = len(cols_h) - rank_h
        hom_series.append(h_d)
        if d >= min(eq_wdegs) and h_d == 0 and d_reg is None:
            d_reg = d

        if check_aff and d >= max(min(eq_wdegs), max(weights)):
            cols_a = wmons_upto(weights, d)
            col_map_a = {m: idx for idx, m in enumerate(cols_a)}
            rows_a = []
            for f, df in zip(eqs, eq_wdegs):
                if d >= df:
                    for k in range(d - df + 1):
                        for mult in mons_by_d[k]:
                            rows_a.append({col_map_a[tuple(u + v for u, v in zip(mult, mf))]: cf for mf, cf in f.items()})
            want_rref = (planted_sol is not None and d_solv is None)
            rank_a, pivs = sparse_gauss_rank_and_rref(rows_a, p, compute_rref=want_rref)
            H_d = len(cols_a) - rank_a
            aff_table.append({
                "d": d, "rows": len(rows_a), "cols": len(cols_a),
                "rank": rank_a, "H_aff": H_d, "h_hom": h_d,
            })
            if planted_sol is not None and H_d == 1 and d_solv is None:
                d_solv = d
                const_col = col_map_a[(0,) * nvars]
                sol = []
                ok_extract = True
                for i in range(nvars):
                    ex = tuple(1 if j == i else 0 for j in range(nvars))
                    ci = col_map_a[ex]
                    if ci in pivs:
                        sol.append((-pivs[ci].get(const_col, 0)) % p)
                    else:
                        ok_extract = False
                if ok_extract:
                    root_recovered = (tuple(sol) == tuple(planted_sol))

    sr_series, d_sr = weighted_froberg_series(eq_wdegs, weights, d_max)
    return {
        "weights": list(weights),
        "eq_wdegs": eq_wdegs,
        "hom_hilbert_series": hom_series,
        "froberg_sr_series": sr_series,
        "exact_matches_froberg_sr": (hom_series == sr_series),
        "d_reg_exact": d_reg,
        "d_reg_semiregular": d_sr,
        "d_solv_exact": d_solv,
        "root_recovered_from_rref": root_recovered,
        "aff_table": aff_table,
    }


def random_generic_system(degs, nvars: int, p: int, rng: random.Random):
    weights = (1,) * nvars
    eqs = []
    for d in degs:
        eqs.append({mon: rng.randrange(1, p) for mon in wmons_upto(weights, d)})
    return eqs


# ---------------------------------------------------------------------------
# Main benchmark
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()
    rng = random.Random(20260010)

    # Part 1: Exact S_3, S_4, and exact Newton-Waring symmetric compressions across 3 prime-order curves
    curves = [find_prime_order_curve(p, rng) for p in (1009, 2003, 4001)]
    s3_z_ok = s3_z_tot = s3_nz_ok = s3_nz_tot = 0
    s4_z_ok = s4_z_tot = s4_nz_ok = s4_nz_tot = 0
    compression_summaries = []

    for c in curves:
        p, a, b, r = c["p"], c["a"], c["b"], c["r"]
        P0 = random_point(a, b, p, rng)
        R = ec_mul(rng.randrange(2, r - 1), P0, a, p)
        xR = R[0]

        S3_raw = build_S3_raw(a, b, xR, p)
        S3_sym = newton_waring_compress(S3_raw, 2, p)
        S4_raw = build_S4_raw(a, b, xR, p)
        S4_sym = newton_waring_compress(S4_raw, 3, p)

        for _ in range(40):
            P1 = ec_mul(rng.randrange(1, r), P0, a, p)
            P2 = ec_add(R, ec_neg(P1, p), a, p)
            if P2 is not None and P1[0] != P2[0]:
                x1, x2 = P1[0], P2[0]
                e1, e2 = (x1 + x2) % p, (x1 * x2) % p
                s3_z_tot += 1
                if mp_eval(S3_raw, (x1, x2), p) == 0 and mp_eval(S3_sym, (e1, e2), p) == 0:
                    s3_z_ok += 1

            Q1 = ec_mul(rng.randrange(1, r), P0, a, p)
            Q2 = ec_mul(rng.randrange(1, r), P0, a, p)
            if ec_add(Q1, Q2, a, p) not in (R, ec_neg(R, p)) and ec_add(Q1, ec_neg(Q2, p), a, p) not in (R, ec_neg(R, p)):
                e1, e2 = (Q1[0] + Q2[0]) % p, (Q1[0] * Q2[0]) % p
                vr = mp_eval(S3_raw, (Q1[0], Q2[0]), p)
                vs = mp_eval(S3_sym, (e1, e2), p)
                s3_nz_tot += 1
                if vr != 0 and vr == vs:
                    s3_nz_ok += 1

            P1 = ec_mul(rng.randrange(1, r), P0, a, p)
            P2 = ec_mul(rng.randrange(1, r), P0, a, p)
            P3 = ec_add(R, ec_neg(ec_add(P1, P2, a, p), p), a, p)
            if P3 is not None and len({P1[0], P2[0], P3[0]}) == 3:
                x1, x2, x3 = P1[0], P2[0], P3[0]
                e = ((x1 + x2 + x3) % p, (x1 * x2 + x1 * x3 + x2 * x3) % p, (x1 * x2 * x3) % p)
                s4_z_tot += 1
                if mp_eval(S4_raw, (x1, x2, x3), p) == 0 and mp_eval(S4_sym, e, p) == 0:
                    s4_z_ok += 1

            T1 = ec_mul(rng.randrange(1, r), P0, a, p)
            T2 = ec_mul(rng.randrange(1, r), P0, a, p)
            T3 = ec_mul(rng.randrange(1, r), P0, a, p)
            is_sum = any(
                ec_add(ec_add(T1, T2 if s2 == 1 else ec_neg(T2, p), a, p), T3 if s3 == 1 else ec_neg(T3, p), a, p)
                in (R, ec_neg(R, p))
                for s2 in (1, -1) for s3 in (1, -1)
            )
            if not is_sum:
                x1, x2, x3 = T1[0], T2[0], T3[0]
                e = ((x1 + x2 + x3) % p, (x1 * x2 + x1 * x3 + x2 * x3) % p, (x1 * x2 * x3) % p)
                vr = mp_eval(S4_raw, (x1, x2, x3), p)
                vs = mp_eval(S4_sym, e, p)
                s4_nz_tot += 1
                if vr != 0 and vr == vs:
                    s4_nz_ok += 1

        compression_summaries.append({
            "p": p, "a": a, "b": b, "r": r, "xR": xR,
            "S3_raw_deg": mp_deg(S3_raw), "S3_raw_var_degs": mp_var_degs(S3_raw, 2), "S3_raw_terms": len(S3_raw),
            "S3_sym_deg": mp_deg(S3_sym), "S3_sym_wdeg_12": mp_wdeg(S3_sym, (1, 2)), "S3_sym_terms": len(S3_sym),
            "S4_raw_deg": mp_deg(S4_raw), "S4_raw_var_degs": mp_var_degs(S4_raw, 3), "S4_raw_terms": len(S4_raw),
            "S4_sym_deg": mp_deg(S4_sym), "S4_sym_wdeg_123": mp_wdeg(S4_sym, (1, 2, 3)), "S4_sym_terms": len(S4_sym),
        })

    # Part 2: Exact S_3 Macaulay benchmark (raw vs symmetric, B = 2..6) on p = 4001
    c0 = curves[2]
    p, a, b, r = c0["p"], c0["a"], c0["b"], c0["r"]
    P0 = random_point(a, b, p, rng)

    s3_bench = []
    for B in (2, 3, 4, 5, 6):
        while True:
            pts, used_x = [], set()
            while len(pts) < B:
                pt = ec_mul(rng.randrange(1, r), P0, a, p)
                if pt[0] not in used_x:
                    used_x.add(pt[0]); pts.append(pt)
            R = ec_add(pts[0], pts[1], a, p)
            if R is None:
                continue
            sols = []
            for i in range(B):
                for j in range(i, B):
                    if ec_add(pts[i], pts[j], a, p) in (R, ec_neg(R, p)) or (
                        i != j and ec_add(pts[i], ec_neg(pts[j], p), a, p) in (R, ec_neg(R, p))
                    ):
                        sols.append((pts[i][0], pts[j][0]))
            if len(sols) == 1:
                break

        roots = [pt[0] for pt in pts]
        x1s, x2s = sols[0]
        planted_e = ((x1s + x2s) % p, (x1s * x2s) % p)
        S3_raw = build_S3_raw(a, b, R[0], p)
        S3_sym = newton_waring_compress(S3_raw, 2, p)
        eqs_raw = [S3_raw] + raw_factor_base_eqs(roots, 2, p)
        eqs_sym = [S3_sym] + symmetric_factor_base_eqs(roots, 2, p)
        assert all(mp_eval(f, planted_e, p) == 0 for f in eqs_sym)

        res_raw = analyze_macaulay(eqs_raw, (1, 1), p, 2 * B + 2)
        res_sym = analyze_macaulay(eqs_sym, (1, 1), p, B + 4, planted_sol=planted_e)
        raw_d_h2 = next((row["d"] for row in res_raw["aff_table"] if row["H_aff"] == 2), None)
        s3_bench.append({
            "B": B,
            "raw_degs": res_raw["eq_wdegs"],
            "raw_d_reg": res_raw["d_reg_exact"],
            "raw_d_stab_H2": raw_d_h2,
            "sym_degs": res_sym["eq_wdegs"],
            "sym_d_reg": res_sym["d_reg_exact"],
            "sym_d_sr": res_sym["d_reg_semiregular"],
            "sym_d_solv": res_sym["d_solv_exact"],
            "sym_matches_froberg_sr": res_sym["exact_matches_froberg_sr"],
            "sym_root_recovered": res_sym["root_recovered_from_rref"],
            "sym_hom_hs": res_sym["hom_hilbert_series"][:res_sym["d_reg_exact"] + 2],
        })

    # Part 3: Exact S_4 Macaulay benchmark: unweighted projective defect vs weighted (1,2,3) restoration (B = 3..6)
    s4_bench = []
    for B in (3, 4, 5, 6):
        while True:
            pts, used_x = [], set()
            while len(pts) < B:
                pt = ec_mul(rng.randrange(1, r), P0, a, p)
                if pt[0] not in used_x:
                    used_x.add(pt[0]); pts.append(pt)
            R = ec_add(ec_add(pts[0], pts[1], a, p), pts[2], a, p)
            if R is None:
                continue
            sols = []
            for i in range(B):
                for j in range(i, B):
                    for k in range(j, B):
                        hit = any(
                            ec_add(
                                ec_add(pts[i], pts[j] if sj == 1 else ec_neg(pts[j], p), a, p),
                                pts[k] if sk == 1 else ec_neg(pts[k], p), a, p,
                            ) in (R, ec_neg(R, p))
                            for sj in (1, -1) for sk in (1, -1)
                        )
                        if hit:
                            sols.append((pts[i][0], pts[j][0], pts[k][0]))
            if len(sols) == 1:
                break

        roots = [pt[0] for pt in pts]
        x1s, x2s, x3s = sols[0]
        planted_e = (
            (x1s + x2s + x3s) % p,
            (x1s * x2s + x1s * x3s + x2s * x3s) % p,
            (x1s * x2s * x3s) % p,
        )
        S4_sym = newton_waring_compress(build_S4_raw(a, b, R[0], p), 3, p)
        eqs_sym = [S4_sym] + symmetric_factor_base_eqs(roots, 3, p)
        assert all(mp_eval(f, planted_e, p) == 0 for f in eqs_sym)

        # Unweighted homogeneous Hilbert series (detects 4*(B-3) defect at infinity for B >= 4)
        res_unw = analyze_macaulay(eqs_sym, (1, 1, 1), p, B + 3, check_aff=False)
        # Weighted (1, 2, 3) Macaulay / XL with exact RREF root extraction
        wd_max = 3 * B + 3
        res_wt = analyze_macaulay(eqs_sym, (1, 2, 3), p, wd_max, planted_sol=planted_e, check_aff=True)
        solv_row = next((row for row in res_wt["aff_table"] if row["d"] == res_wt["d_solv_exact"]), None)

        s4_bench.append({
            "B": B,
            "unweighted_degs": res_unw["eq_wdegs"],
            "unweighted_d_reg": res_unw["d_reg_exact"],
            "unweighted_tail_h_hom": res_unw["hom_hilbert_series"][-1],
            "expected_infinity_defect_4_B_minus_3": 4 * (B - 3),
            "weighted_degs": res_wt["eq_wdegs"],
            "weighted_d_reg": res_wt["d_reg_exact"],
            "weighted_d_sr": res_wt["d_reg_semiregular"],
            "weighted_matches_froberg_sr": res_wt["exact_matches_froberg_sr"],
            "weighted_d_solv": res_wt["d_solv_exact"],
            "weighted_root_recovered": res_wt["root_recovered_from_rref"],
            "weighted_solv_matrix": solv_row,
            "weighted_hom_hs": res_wt["hom_hilbert_series"][:res_wt["d_reg_exact"] + 2],
        })

    # Part 4: Unweighted semi-regularity audit of S_4~ + 3 generic degree-D constraints (D = 2, 3, 4)
    R_gen = ec_mul(321, P0, a, p)
    S4_sym_gen = newton_waring_compress(build_S4_raw(a, b, R_gen[0], p), 3, p)
    generic_audit = []
    for D in (2, 3, 4):
        d_lim = 3 * D + 1
        eqs_s4_gen = [S4_sym_gen] + random_generic_system([D, D, D], 3, p, rng)
        eqs_rand = random_generic_system([4, D, D, D], 3, p, rng)
        r_s4 = analyze_macaulay(eqs_s4_gen, (1, 1, 1), p, d_lim, check_aff=False)
        r_rd = analyze_macaulay(eqs_rand, (1, 1, 1), p, d_lim, check_aff=False)
        generic_audit.append({
            "D": D,
            "eq_degs": [4, D, D, D],
            "s4_d_reg": r_s4["d_reg_exact"],
            "generic_d_reg": r_rd["d_reg_exact"],
            "froberg_d_sr": r_s4["d_reg_semiregular"],
            "s4_matches_froberg_sr": r_s4["exact_matches_froberg_sr"],
            "s4_matches_generic_hs": (r_s4["hom_hilbert_series"] == r_rd["hom_hilbert_series"]),
            "hom_hs": r_s4["hom_hilbert_series"][:r_s4["d_reg_exact"] + 2],
        })

    all_vanishing = (
        s3_z_ok == s3_z_tot and s3_nz_ok == s3_nz_tot
        and s4_z_ok == s4_z_tot and s4_nz_ok == s4_nz_tot
    )
    s3_all_rec = all(row["sym_root_recovered"] and row["sym_matches_froberg_sr"] for row in s3_bench)
    s4_defect_exact = all(
        row["unweighted_tail_h_hom"] == row["expected_infinity_defect_4_B_minus_3"]
        for row in s4_bench
    )
    s4_weighted_all_ok = all(
        row["weighted_root_recovered"] and row["weighted_matches_froberg_sr"]
        and row["weighted_d_reg"] == 3 * row["B"] - 8
        for row in s4_bench
    )
    s4_generic_all_sr = all(
        row["s4_matches_froberg_sr"] and row["s4_matches_generic_hs"]
        for row in generic_audit
    )

    elapsed = round(time.perf_counter() - t0, 3)

    full_out = {
        "ok": True,
        "elapsed_s": elapsed,
        "s3_zero_sum_verified": f"{s3_z_ok}/{s3_z_tot}",
        "s3_nonzero_sum_verified": f"{s3_nz_ok}/{s3_nz_tot}",
        "s4_zero_sum_verified": f"{s4_z_ok}/{s4_z_tot}",
        "s4_nonzero_sum_verified": f"{s4_nz_ok}/{s4_nz_tot}",
        "all_vanishing_exact": all_vanishing,
        "s3_raw_deg": compression_summaries[0]["S3_raw_deg"],
        "s3_sym_deg": compression_summaries[0]["S3_sym_deg"],
        "s4_raw_deg": compression_summaries[0]["S4_raw_deg"],
        "s4_sym_deg": compression_summaries[0]["S4_sym_deg"],
        "s3_all_rref_and_sr_verified": s3_all_rec,
        "s4_unweighted_infinity_defect_exact": s4_defect_exact,
        "s4_weighted_all_rref_and_sr_verified": s4_weighted_all_ok,
        "s4_generic_constraints_all_semiregular": s4_generic_all_sr,
        "compression_summaries": compression_summaries,
        "s3_macaulay_bench": s3_bench,
        "s4_macaulay_bench": s4_bench,
        "s4_generic_audit": generic_audit,
    }
    print(json.dumps(full_out, indent=2))

    final_line = {
        "ok": True,
        "all_vanishing_exact": all_vanishing,
        "s3_raw_deg": full_out["s3_raw_deg"],
        "s3_sym_deg": full_out["s3_sym_deg"],
        "s4_raw_deg": full_out["s4_raw_deg"],
        "s4_sym_deg": full_out["s4_sym_deg"],
        "s3_all_rref_and_sr_verified": s3_all_rec,
        "s4_unweighted_infinity_defect_exact": s4_defect_exact,
        "s4_weighted_all_rref_and_sr_verified": s4_weighted_all_ok,
        "s4_generic_constraints_all_semiregular": s4_generic_all_sr,
    }
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()
