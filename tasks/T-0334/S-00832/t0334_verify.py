#!/usr/bin/env python3
"""
Complete self-contained certification script for T-0334:
  Classify exceptional nonzero target specializations of S4 on prime-order j=0 curves.
Zero external dependencies (pure Python 3 standard library).
"""
import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction

# --- 1. Exact multivariate polynomial arithmetic over Z[x1, x2, x3, xR, b] ---
NV = 5  # (x1, x2, x3, xR, b)

def p_add(a, b):
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) + v
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res

def p_sub(a, b):
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) - v
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res

def p_mul(a, b):
    if not a or not b:
        return {}
    res = defaultdict(int)
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            res[(k1[0]+k2[0], k1[1]+k2[1], k1[2]+k2[2], k1[3]+k2[3], k1[4]+k2[4])] += v1 * v2
    return {k: v for k, v in res.items() if v != 0}

def p_scale(a, c):
    return {} if c == 0 else {k: v * c for k, v in a.items()}

def p_pow(a, n):
    res = {(0, 0, 0, 0, 0): 1}
    base = a
    while n > 0:
        if n & 1:
            res = p_mul(res, base)
        base = p_mul(base, base)
        n >>= 1
    return res

def var(i):
    e = [0] * NV
    e[i] = 1
    return {tuple(e): 1}

X1, X2, X3, XR, B = [var(i) for i in range(5)]

def s3_coeffs(u, v):
    umv = p_sub(u, v)
    upv = p_add(u, v)
    uv = p_mul(u, v)
    A = p_mul(umv, umv)
    Bc = p_scale(p_add(p_mul(upv, uv), p_scale(B, 2)), -2)
    C = p_sub(p_mul(uv, uv), p_scale(p_mul(B, upv), 4))
    return A, Bc, C

def res_quad(A, Bc, C, D, E, F):
    af_cd = p_sub(p_mul(A, F), p_mul(C, D))
    ae_bd = p_sub(p_mul(A, E), p_mul(Bc, D))
    bf_ce = p_sub(p_mul(Bc, F), p_mul(C, E))
    return p_sub(p_mul(af_cd, af_cd), p_mul(ae_bd, bf_ce))

A1, B1, C1 = s3_coeffs(X1, X2)
A2, B2, C2 = s3_coeffs(X3, XR)
S4 = res_quad(A1, B1, C1, A2, B2, C2)

raw_coeffs = defaultdict(dict)
for (i, j, k, r, bb), v in S4.items():
    raw_coeffs[(i, j, k)][(r, bb)] = v

# Certify symmetry in (x1, x2, x3)
assert len(raw_coeffs) == 125
for (i, j, k), c in raw_coeffs.items():
    for perm in ((i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)):
        assert raw_coeffs[perm] == c
assert raw_coeffs[(4, 3, 2)] == {(3, 0): 4, (0, 1): -8}

# Unique elementary symmetric expansion
E1 = p_add(p_add(X1, X2), X3)
E2 = p_add(p_add(p_mul(X1, X2), p_mul(X1, X3)), p_mul(X2, X3))
E3 = p_mul(p_mul(X1, X2), X3)
E1p = [p_pow(E1, n) for n in range(5)]
E2p = [p_pow(E2, n) for n in range(5)]
E3p = [p_pow(E3, n) for n in range(5)]

rem = {mon: dict(c) for mon, c in raw_coeffs.items()}
sym_coeffs = {}
while rem:
    lead = max(rem.keys())
    i, j, k = lead
    a1, a2, a3 = i - j, j - k, k
    c_lead = dict(rem[lead])
    sym_coeffs[(a1, a2, a3)] = c_lead
    prod = p_mul(p_mul(E1p[a1], E2p[a2]), E3p[a3])
    for (pi, pj, pk, _, _), pv in prod.items():
        mon = (pi, pj, pk)
        cur = rem.get(mon, {})
        for (cr, cbb), cv in c_lead.items():
            nv = cur.get((cr, cbb), 0) - cv * pv
            if nv:
                cur[(cr, cbb)] = nv
            elif (cr, cbb) in cur:
                del cur[(cr, cbb)]
        if cur:
            rem[mon] = cur
        elif mon in rem:
            del rem[mon]

assert len(sym_coeffs) == 35
reexp = {}
for (a1, a2, a3), c_rb in sym_coeffs.items():
    prod = p_mul(p_mul(E1p[a1], E2p[a2]), E3p[a3])
    c_full = {(0, 0, 0, r, bb): v for (r, bb), v in c_rb.items()}
    reexp = p_add(reexp, p_mul(c_full, prod))
assert reexp == S4

raw_orbits = {}
for (i, j, k), c in raw_coeffs.items():
    orb = tuple(sorted((i, j, k), reverse=True))
    raw_orbits[orb] = (raw_orbits.get(orb, (0, c))[0] + 1, c)

def analyze_rb_poly(poly):
    min_r = min(r for (r, _) in poly)
    min_bb = min(bb for (_, bb) in poly)
    t_poly = {(r - min_r) // 3: v for (r, bb), v in poly.items()}
    max_t = max(t_poly)
    coeffs = [t_poly.get(d, 0) for d in range(max_t + 1)]
    g = 0
    for c in coeffs:
        g = math.gcd(g, abs(c))
    if coeffs[-1] < 0:
        g = -g
    prim = tuple(c // g for c in coeffs)
    return g, min_r, min_bb, prim

raw_t_roots = set()
sym_t_roots = set()
for orb, (sz, poly) in raw_orbits.items():
    _, _, _, prim = analyze_rb_poly(poly)
    if len(prim) == 2:
        raw_t_roots.add(Fraction(-prim[0], prim[1]))
for mon, poly in sym_coeffs.items():
    _, _, _, prim = analyze_rb_poly(poly)
    if len(prim) == 2:
        sym_t_roots.add(Fraction(-prim[0], prim[1]))

all_t_roots = sorted(raw_t_roots | sym_t_roots)
assert len(raw_t_roots) == 7
assert len(sym_t_roots) == 10
assert len(all_t_roots) == 14

def eval_support_mod_p(xR, b, p):
    xR %= p
    b %= p
    raw_nz = 0
    for orb, (sz, poly) in raw_orbits.items():
        val = sum(c * pow(xR, r, p) * pow(b, bb, p) for (r, bb), c in poly.items()) % p
        if val != 0:
            raw_nz += sz
    sym_nz = 0
    for mon, poly in sym_coeffs.items():
        val = sum(c * pow(xR, r, p) * pow(b, bb, p) for (r, bb), c in poly.items()) % p
        if val != 0:
            sym_nz += 1
    return raw_nz, sym_nz

# --- 2. Primality and EC verification ---
def is_prime(n):
    if n < 2:
        return False
    for s in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n == s:
            return True
        if n % s == 0:
            return False
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True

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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R, Q = None, P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R

def count_points_j0(p, b):
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        v = (x * x * x + b) % p
        if v == 0:
            cnt += 1
        elif pow(v, exp, p) == 1:
            cnt += 2
    return cnt

# --- 3. Reproduce 28-bit counterexample ---
p28, b28, r28, R28 = 268435147, 3, 268402669, (42208056, 3)
assert is_prime(p28) and is_prime(r28)
assert (R28[1]**2 - R28[0]**3 - b28) % p28 == 0
assert (pow(R28[0], 3, p28) - 2 * b28) % p28 == 0
assert ec_mul(r28, R28, p28) is None
lo28 = p28 + 1 - 2 * math.isqrt(p28) - 2
hi28 = p28 + 1 + 2 * math.isqrt(p28) + 2
assert [k * r28 for k in range(lo28 // r28, hi28 // r28 + 2) if lo28 <= k * r28 <= hi28] == [r28]
raw28, sym28 = eval_support_mod_p(R28[0], b28, p28)
assert (raw28, sym28) == (100, 33)

# --- 4. Verify all 12 reachable nonzero t-loci on synthetic prime-order (h=1) toy curves ---
toy_witnesses = [
    ("2",     67, 32,  79, (4, 37),   100, 33),
    ("-2",    67, 32,  79, (18, 54),  119, 33),
    ("4",     67,  2,  73, (2, 55),   116, 35),
    ("12",    67,  2,  73, (36, 19),  122, 35),
    ("-2/3",  67, 32,  79, (1, 10),   121, 35),
    ("-6/5",  73, 59,  67, (27, 55),  124, 35),
    ("1/2",   61,  2,  61, (1, 8),    125, 33),
    ("5",     79,  3,  97, (17, 52),  125, 34),
    ("-2/5",  73, 59,  67, (4, 59),   125, 34),
    ("-3/8",  97, 21, 103, (15, 1),   125, 34),
    ("-8/3",  97,  5,  79, (26, 11),  125, 34),
    ("-16",   67, 32,  79, (36, 49),  125, 34),
]
for t_str, p, b, r, pt, exp_raw, exp_sym in toy_witnesses:
    assert is_prime(p) and is_prime(r)
    assert count_points_j0(p, b) == r
    assert (pt[1]**2 - pt[0]**3 - b) % p == 0
    assert ec_mul(r, pt, p) is None
    tf = Fraction(t_str)
    assert (tf.denominator * pow(pt[0], 3, p) - tf.numerator * b) % p == 0
    rn, sn = eval_support_mod_p(pt[0], b, p)
    assert (rn, sn) == (exp_raw, exp_sym), f"Mismatch for {t_str}: {(rn, sn)} != {(exp_raw, exp_sym)}"

# --- 5. Verify p=7 generic symmetric support drop (125 -> 125 raw, 35 -> 33 sym) ---
assert eval_support_mod_p(1, 6, 7) == (125, 33)

# --- 6. Character-theoretic sharp upper bounds over all p > 7, p == 1 mod 3, h = 1 ---
def factor_frac(fr):
    n, d = fr.numerator, fr.denominator
    exps = {-1: 0, 2: 0, 3: 0, 5: 0, 13: 0}
    if n < 0:
        exps[-1] = 1
        n = -n
    for pf in (2, 3, 5, 13):
        while n % pf == 0:
            exps[pf] += 1
            n //= pf
        while d % pf == 0:
            exps[pf] -= 1
            d //= pf
    assert n == 1 and d == 1
    return exps

reachable = [t for t in all_t_roots if t not in (Fraction(-4, 1), Fraction(1, 1))]
assert len(reachable) == 12
parsed = [(t, t in raw_t_roots, t in sym_t_roots, factor_frac(t), factor_frac(t + 1)) for t in reachable]

max_raw_loci = max_sym_loci = max_union_loci = 0
for c2_m1, c2_2, c2_5, c2_13 in itertools.product((0, 1), repeat=4):
    c2 = {-1: c2_m1, 2: c2_2, 3: c2_m1, 5: c2_5, 13: c2_13}
    for c3_2, c3_3, c3_5 in itertools.product((0, 1, 2), repeat=3):
        c3 = {-1: 0, 2: c3_2, 3: c3_3, 5: c3_5, 13: 0}
        rc = sc = uc = 0
        for _, is_r, is_s, ft, ft1 in parsed:
            if sum(e * c3[k] for k, e in ft.items()) % 3 == 1 and sum(e * c2[k] for k, e in ft1.items()) % 2 == 1:
                uc += 1
                if is_r:
                    rc += 1
                if is_s:
                    sc += 1
        max_raw_loci = max(max_raw_loci, rc)
        max_sym_loci = max(max_sym_loci, sc)
        max_union_loci = max(max_union_loci, uc)

assert (max_raw_loci, max_sym_loci, max_union_loci) == (4, 5, 6)

out = {
    "generic_raw": 125,
    "generic_sym": 35,
    "reexpansion_certified": True,
    "raw_t_loci_count": 7,
    "sym_t_loci_count": 10,
    "union_nonzero_t_loci_count": 14,
    "reachable_h1_nonzero_t_loci_count": 12,
    "unreachable_h1_t_loci": ["0", "-4", "1"],
    "counterexample_28bit_support": [raw28, sym28],
    "toy_witnesses_verified": len(toy_witnesses),
    "p7_generic_support": [125, 33],
    "sharp_max_nonzero_points_p_gt_7": {
        "raw": 6 * max_raw_loci,
        "sym": 6 * max_sym_loci,
        "union": 6 * max_union_loci,
        "t_eq_2": 6,
    },
}
print(json.dumps(out, separators=(",", ":")))
