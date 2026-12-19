#!/usr/bin/env python3
"""T-2069: deterministic stdlib-only finite-field resultant-exception census II.

Orders A in {5,7,9,10,14,15,16,18,20,21,22,24}; primes p in [5,200] not
dividing A; the five >200 exception primes 241,257,331,683,5419; five control
primes 211,223,227,229,233; and the eight degenerate p|A cells (reported
separately).  No third-party packages and no peer code are used.
"""
import json
import math
import sys
import time

S = [11, 13, 17, 19, 23, 25, 26, 27, 28, 30, 32, 33, 36]
# Big-prime cells (A,p) -> (predicted extra-pair count, predicted c3).
PRED_BIG = {
    (11, 683): (3, 3),
    (13, 2731): (3, 3),
    (17, 239): (6, 6), (17, 43691): (3, 3),
    (19, 457): (6, 6), (19, 174763): (3, 3),
    (23, 691): (6, 6), (23, 829): (6, 6), (23, 2796203): (3, 3),
    (25, 251): (3, 3), (25, 1601): (6, 6), (25, 4051): (3, 3), (25, 4651): (6, 6),
    (26, 521): (6, 6), (26, 2731): (3, 3), (26, 8191): (3, 3),
    (27, 271): (6, 8), (27, 379): (6, 8), (27, 87211): (3, 5),
    (30, 271): (6, 8), (30, 331): (3, 5),
    (32, 257): (9, 9), (32, 353): (6, 6), (32, 449): (6, 6), (32, 65537): (3, 3),
    (33, 331): (6, 8), (33, 397): (6, 8), (33, 683): (3, 5),
    (33, 1453): (6, 8), (33, 4357): (6, 8), (33, 20857): (3, 5),
    (36, 757): (6, 8),
}
BIG = sorted(PRED_BIG.keys())  # (A,p) order
BIG_PRIMES = sorted(set(p for _, p in BIG))
CONTROLS = [211, 223, 227, 229, 233]
PRED_EXC = {
    11: [23],
    13: [53],
    17: [103],
    19: [7, 191],
    23: [47],
    25: [11, 101, 151],
    26: [53, 79, 131],
    27: [19, 109, 163],
    28: [5, 13, 29, 43, 113, 127, 197],
    30: [7, 11, 31, 61, 151],
    32: [5, 7, 17, 47, 97, 193],
    33: [23, 67],
    36: [5, 7, 13, 17, 19, 37, 73, 109, 181],
}
PRED_V2 = {(23, 47), (28, 13), (28, 29), (28, 43), (28, 127),
           (30, 11), (30, 31), (32, 47), (32, 257),
           (33, 23), (33, 67), (33, 683),
           (36, 17), (36, 19), (36, 37), (36, 73)}
PRED_VGE3 = {(25, 11): 5, (27, 19): 3, (32, 17): 4, (36, 13): 3}
DEGENERATE_EXPECTED = {(11, 11), (13, 13), (17, 17), (19, 19), (23, 23),
                       (25, 5), (26, 13), (28, 7), (30, 5), (33, 11)}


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


def prime_factors(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def primes_between(lo, hi):
    return [p for p in range(lo, hi + 1) if is_prime(p)]


def ord_mod(a, m):
    """multiplicative order of a mod m, assuming gcd(a,m)=1 and m>1."""
    x = a % m
    d = 1
    y = x
    while y != 1:
        y = (y * x) % m
        d += 1
    return d


def vp(n, p):
    if n == 0:
        return None
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


# ---------------------------------------------------------------------------
# Polynomial arithmetic over F_p, low-to-high coefficient lists.
# ---------------------------------------------------------------------------
def ptrim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def prem(a, b, p):
    """remainder of a divided by b over F_p; b nonzero."""
    a = [x % p for x in a]
    b = ptrim(b, p)
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db and a:
        coeff = (a[-1] * inv_lc) % p
        shift = len(a) - 1 - db
        if coeff:
            for i in range(db + 1):
                a[shift + i] = (a[shift + i] - coeff * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def pgcd(a, b, p):
    a = ptrim(a, p)
    b = ptrim(b, p)
    while b:
        a, b = b, prem(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [(x * inv) % p for x in a]
    return a


def mul_mod_low(a, b, mod_low, p, d):
    """Multiply two degree<d polynomials modulo monic z^d + mod_low."""
    tmp = [0] * (2 * d - 1)
    for i in range(d):
        ai = a[i]
        if ai:
            for j in range(d):
                bj = b[j]
                if bj:
                    tmp[i + j] += ai * bj
    for k in range(2 * d - 2, d - 1, -1):
        t = tmp[k] % p
        if t:
            off = k - d
            for i in range(d):
                ci = mod_low[i]
                if ci:
                    tmp[off + i] -= t * ci
    return tuple(tmp[i] % p for i in range(d))


def pow_mod_low(a, e, mod_low, p, d):
    one = (1,) + (0,) * (d - 1)
    res = one
    base = a
    while e:
        if e & 1:
            res = mul_mod_low(res, base, mod_low, p, d)
        e >>= 1
        if e:
            base = mul_mod_low(base, base, mod_low, p, d)
    return res


def rabin_irreducible(mod_low, p):
    """Rabin irreducibility test for monic f(z)=z^d + sum mod_low[i] z^i."""
    d = len(mod_low)
    if d == 1:
        return True
    if mod_low[0] % p == 0:
        return False
    x = (0, 1) + (0,) * (d - 2)
    powers = [None] * (d + 1)
    h = x
    for j in range(1, d + 1):
        h = pow_mod_low(h, p, mod_low, p, d)
        powers[j] = h
    if powers[d] != x:
        return False
    for q in prime_factors(d):
        hq = powers[d // q]
        diff = list(hq)
        diff[1] = (diff[1] - 1) % p
        g = pgcd(list(mod_low) + [1], diff, p)
        if len(g) != 1:
            return False
    return True


_IRRED_CACHE = {}


def find_irreducible(p, d):
    """Deterministic search for a monic irreducible degree-d polynomial."""
    if d == 1:
        return tuple()
    key = (p, d)
    if key in _IRRED_CACHE:
        return _IRRED_CACHE[key]
    n = 0
    while True:
        code = n
        c = [0] * d
        for i in range(1, d):
            c[i] = code % p
            code //= p
        c[0] = 1 + (code % (p - 1))
        n += 1
        if rabin_irreducible(tuple(c), p):
            res = tuple(c)
            _IRRED_CACHE[key] = res
            return res


# ---------------------------------------------------------------------------
# Field F_{p^d} = F_p[z]/(z^d + mod_low)
# ---------------------------------------------------------------------------
class Field:
    __slots__ = ("p", "d", "mod_low", "zero", "one", "neg_one")

    def __init__(self, p, d, mod_low):
        self.p = p
        self.d = d
        self.mod_low = tuple(mod_low)
        self.zero = (0,) * d
        self.one = (1,) + (0,) * (d - 1)
        self.neg_one = ((p - 1) % p,) + (0,) * (d - 1)

    def add(self, a, b):
        p = self.p
        return tuple((a[i] + b[i]) % p for i in range(self.d))

    def sub(self, a, b):
        p = self.p
        return tuple((a[i] - b[i]) % p for i in range(self.d))

    def mul(self, a, b):
        p = self.p
        d = self.d
        if d == 1:
            return ((a[0] * b[0]) % p,)
        return mul_mod_low(a, b, self.mod_low, p, d)

    def pow(self, a, e):
        if self.d == 1:
            return (pow(a[0], e, self.p),)
        return pow_mod_low(a, e, self.mod_low, self.p, self.d)

    def scalar(self, c):
        return (c % self.p,) + (0,) * (self.d - 1)


def find_root_of_unity(field, m):
    """Return explicit g of exact order m in field (m=1 -> one)."""
    if m == 1:
        return field.one
    p, d = field.p, field.d
    q = p ** d
    assert (q - 1) % m == 0
    e = (q - 1) // m
    qs = prime_factors(m)

    def attempt(a):
        if a == field.zero:
            return None
        y = field.pow(a, e)
        if y == field.one:
            return None
        for qq in qs:
            if field.pow(y, m // qq) == field.one:
                return None
        # y^m = 1 is guaranteed by construction; assert in caller
        return y

    seen = set()
    if d == 1:
        for a0 in range(2, p):
            a = (a0,)
            if a in seen:
                continue
            seen.add(a)
            y = attempt(a)
            if y is not None:
                return y
        for a0 in range(1, p):
            a = (a0,)
            if a not in seen:
                y = attempt(a)
                if y is not None:
                    return y
    else:
        # First sweep z+c (c=0..p-1), then a deterministic LCG over all tuples.
        for c in range(p):
            a = (c,) + (1,) + (0,) * (d - 2)
            seen.add(a)
            y = attempt(a)
            if y is not None:
                return y
        state = 0x12345678
        while True:
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            code = state
            digits = []
            for _ in range(d):
                digits.append(code % p)
                code //= p
            a = tuple(digits)
            if a in seen or a == field.zero:
                continue
            seen.add(a)
            y = attempt(a)
            if y is not None:
                return y
    raise RuntimeError("no root found")


# ---------------------------------------------------------------------------
# Integer cyclotomic polynomials and exact resultants.
# ---------------------------------------------------------------------------
def int_poly_div_exact(num, den):
    """Exact division num/den in Z[x], low-to-high coefficient lists."""
    num = list(num)
    den = list(den)
    while len(num) > 1 and num[-1] == 0:
        num.pop()
    while len(den) > 1 and den[-1] == 0:
        den.pop()
    assert den[-1] in (1, -1)
    dn = len(den) - 1
    nn = len(num) - 1
    if nn < dn:
        assert all(x == 0 for x in num)
        return [0]
    q = [0] * (nn - dn + 1)
    rem = num[:]
    for k in range(nn - dn, -1, -1):
        c = rem[k + dn] // den[-1]
        q[k] = c
        if c:
            for i in range(dn + 1):
                rem[k + i] -= c * den[i]
    assert all(x == 0 for x in rem), (num, den, rem)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def cyclotomic(n):
    """Cyclotomic polynomial Phi_n as integer coeff list low-to-high."""
    phis = {}
    divs = [d for d in range(1, n + 1) if n % d == 0]
    for d in divs:
        poly = [-1] + [0] * (d - 1) + [1]  # x^d - 1
        for e in divs:
            if e < d and d % e == 0:
                poly = int_poly_div_exact(poly, phis[e])
        phis[d] = poly
    return phis[n]


_PHI_CACHE = {}


def phi_poly(A):
    if A not in _PHI_CACHE:
        _PHI_CACHE[A] = cyclotomic(A)
    return _PHI_CACHE[A]


def f_poly(a, b):
    """X^b*(X^a+1)+1 as integer coeff list low-to-high."""
    deg = max(a + b, b, 0)
    f = [0] * (deg + 1)
    f[0] += 1
    f[b] += 1
    f[a + b] += 1
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def bareiss_det(mat):
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return mat[0][0]
    M = [row[:] for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            piv = None
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    piv = r
                    break
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pivot = M[k][k]
        rowk = M[k]
        for i in range(k + 1, n):
            rowi = M[i]
            mik = rowi[k]
            for j in range(k + 1, n):
                rowi[j] = (rowi[j] * pivot - mik * rowk[j]) // prev
            rowi[k] = 0
        prev = pivot
    return sign * M[n - 1][n - 1]


def resultant_int(P, Q):
    """Exact integer resultant Res(P,Q), low-to-high integer coefficients."""
    P = list(P)
    Q = list(Q)
    while len(P) > 1 and P[-1] == 0:
        P.pop()
    while len(Q) > 1 and Q[-1] == 0:
        Q.pop()
    m = len(P) - 1
    n = len(Q) - 1
    if m == 0:
        return P[0] ** n
    if n == 0:
        return Q[0] ** m
    # descending coefficient rows
    Pd = P[::-1]
    Qd = Q[::-1]
    size = m + n
    M = [[0] * size for _ in range(size)]
    for i in range(n):
        for j, c in enumerate(Pd):
            M[i][i + j] = c
    for i in range(m):
        for j, c in enumerate(Qd):
            M[n + i][i + j] = c
    return bareiss_det(M)


# ---------------------------------------------------------------------------
# Cell computation
# ---------------------------------------------------------------------------
def compute_cell(A, p, kind, field_cache, mod_cache):
    """Return compact row dict/list fields and extra diagnostics.

    kind: 'G' grid [5,200] nondegenerate, 'D' degenerate p|A,
          'H' above-200 exception, 'C' control.
    """
    if kind == "D":
        m = A
        while m % p == 0:
            m //= p
        root_order = m
        d = 1 if m == 1 else ord_mod(p, m)
    else:
        root_order = A
        d = ord_mod(p, A) if p % A else 1
        if A % p == 0:
            raise ValueError("degenerate must use kind D")
    mod_key = (p, d)
    if mod_key not in mod_cache:
        mod_cache[mod_key] = find_irreducible(p, d)
    mod_low = mod_cache[mod_key]
    fkey = (p, d, mod_low)
    if fkey not in field_cache:
        field_cache[fkey] = Field(p, d, mod_low)
    field = field_cache[fkey]
    g = find_root_of_unity(field, root_order)
    # exact-order certification
    assert field.pow(g, root_order) == field.one
    if root_order > 1:
        for q in prime_factors(root_order):
            assert field.pow(g, root_order // q) != field.one
    else:
        assert g == field.one
    # mu_A
    mu = [field.one]
    for k in range(1, root_order):
        mu.append(field.mul(mu[-1], g))
    muset = set(mu)
    assert len(muset) == root_order
    assert field.one in muset
    # closure and inverses
    for i in range(root_order):
        for j in range(root_order):
            prod = field.mul(mu[i], mu[j])
            assert prod in muset
        inv = mu[(root_order - i) % root_order]
        assert field.mul(mu[i], inv) == field.one
    neg_present = field.neg_one in muset
    assert neg_present == (root_order % 2 == 0)
    # exhaustive pair counts
    one = field.one
    zero = field.zero
    c2 = 0
    c3 = 0
    pairs3 = []
    for a in range(root_order):
        u1 = mu[a]
        u1p1 = field.add(u1, one)
        for b in range(root_order):
            u2 = mu[b]
            if field.add(u2, one) == zero and field.mul(u1, u2) == one:
                c2 += 1
            if field.add(field.mul(u2, u1p1), one) == zero:
                c3 += 1
                pairs3.append((a, b))
    pred_c2 = 1 if A % 2 == 0 else 0
    pred_c3 = 2 if A % 3 == 0 else 0
    universal = set()
    if A % 3 == 0:
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
    if kind == "D":
        # Degenerate p|A rows are reported separately, not as char-0 extras.
        universal = set()
        extra = []
    else:
        extra = [(a, b) for (a, b) in pairs3 if (a, b) not in universal]
    row = [p, A, kind, d, root_order, list(mod_low), list(g), c2, c3]
    diag = {
        "pred_c2": pred_c2, "pred_c3": pred_c3,
        "universal": sorted(universal), "extra": extra,
        "pairs3": pairs3, "neg_present": neg_present,
    }
    return row, diag


def build_all():
    t0 = time.time()
    primes = primes_between(5, 200)
    cells = []
    for A in S:
        for p in primes:
            cells.append((A, p, "D" if A % p == 0 else "G"))
    for A, p in BIG:
        cells.append((A, p, "H"))
    for p in CONTROLS:
        for A in S:
            cells.append((A, p, "C"))
    rows = []
    diags = {}
    field_cache = {}
    mod_cache = {}
    for A, p, kind in cells:
        row, diag = compute_cell(A, p, kind, field_cache, mod_cache)
        rows.append(row)
        diags[(A, p, kind)] = diag
    return {
        "t0": t0, "primes": primes, "rows": rows, "diags": diags,
        "cells": cells,
    }


def make_exception_table(rows, diags):
    """Exact exception table for grid and big-prime exception cells (A,p order)."""
    entries = []
    for r in sorted(rows, key=lambda x: (x[1], x[0])):
        p, A, kind, d, m, mod_low, g, c2, c3 = r
        if kind not in ("G", "H"):
            continue
        diag = diags[(A, p, kind)]
        if not diag["extra"]:
            continue
        P = phi_poly(A)
        univ = set(diag["universal"])
        pairs = []
        max_v = 0
        for (a, b) in sorted(diag["pairs3"]):
            R = resultant_int(P, f_poly(a, b))
            is_uni = (a, b) in univ
            if is_uni:
                assert R == 0, (A, p, a, b, R)
                v = None
                pairs.append([a, b, 0, None, 1])
            else:
                assert R != 0 and R % p == 0, (A, p, a, b, R)
                v = vp(R, p)
                max_v = max(max_v, v)
                pairs.append([a, b, R, v, 0])
        entries.append({
            "A": A, "p": p, "scope": "grid" if kind == "G" else "big",
            "pred_c2": diag["pred_c2"], "c2": c2,
            "pred_c3": diag["pred_c3"], "c3": c3,
            "extra_count": len(diag["extra"]), "max_vp": max_v,
            "pairs": pairs,
        })
    return entries


def make_summary(data, entries):
    rows = data["rows"]
    diags = data["diags"]
    deg_all = {}
    deg_grid = {}
    for r in rows:
        d = str(r[3])
        deg_all[d] = deg_all.get(d, 0) + 1
        if r[2] == "G":
            deg_grid[d] = deg_grid.get(d, 0) + 1
    deg_all = {k: deg_all[k] for k in sorted(deg_all, key=int)}
    deg_grid = {k: deg_grid[k] for k in sorted(deg_grid, key=int)}
    # exception sets
    found_sets = {A: [] for A in S}
    for r in rows:
        p, A, kind = r[0], r[1], r[2]
        if kind == "G" and diags[(A, p, kind)]["extra"]:
            found_sets[A].append(p)
    for A in S:
        found_sets[A].sort()
    pred_sets = {A: sorted(PRED_EXC[A]) for A in S}
    sets_match = (found_sets == pred_sets)
    # universal pairs, clean cells and degenerate rows
    univ_cells = 0
    univ_expected = 0
    univ_present = 0
    clean_bad = 0
    c2_deg = c2_nondeg = c3_match_nondeg = c3_dev_nondeg = 0
    deg_rows = []
    controls_extra = 0
    for r in rows:
        p, A, kind, d, m, mod_low, g, c2, c3 = r
        diag = diags[(A, p, kind)]
        if kind == "D":
            if c2 == (1 if A % 2 == 0 else 0):
                c2_deg += 1
            deg_rows.append([p, A, m, d, c2, c3, len(diag["pairs3"])])
            continue
        if c2 == (1 if A % 2 == 0 else 0):
            c2_nondeg += 1
        c3_pred = 2 if A % 3 == 0 else 0
        if c3 == c3_pred:
            c3_match_nondeg += 1
        else:
            c3_dev_nondeg += 1
        if diag["extra"]:
            if kind == "C":
                controls_extra += 1
        else:
            if len(diag["pairs3"]) != c3_pred:
                clean_bad += 1
        if A % 3 == 0:
            univ_cells += 1
            for pr in diag["universal"]:
                univ_expected += 1
                if pr in diag["pairs3"]:
                    univ_present += 1
    deg_rows.sort(key=lambda z: (z[0], z[1]))
    got_deg = {(r[1], r[0]) for r in rows if r[2] == "D"}  # (A,p)
    deg_set_ok = (got_deg == DEGENERATE_EXPECTED)
    # big-prime cell predictions
    big_ok = True
    big_results = []
    for A, p in BIG:
        diag = diags[(A, p, "H")]
        pred_e, pred_c3 = PRED_BIG[(A, p)]
        ex = len(diag["extra"])
        c3 = len(diag["pairs3"])
        big_results.append([A, p, ex, c3])
        if ex != pred_e or c3 != pred_c3:
            big_ok = False
        if not any(e["A"] == A and e["p"] == p for e in entries):
            big_ok = False
    # controls
    controls_ok = (controls_extra == 0)
    # valuation pattern
    pge11 = []
    vge3_pge11 = {}
    lowp = []
    for e in entries:
        A, p, mv = e["A"], e["p"], e["max_vp"]
        if p >= 11:
            pge11.append((A, p, mv))
            if mv >= 3:
                vge3_pge11[(A, p)] = mv
        else:
            lowp.append([A, p, mv])
    vp2 = {(A, p) for (A, p, v) in pge11 if v == 2}
    v2_match = (vp2 == PRED_V2)
    vge3_match = (vge3_pge11 == PRED_VGE3)
    others_ok = all(v == 1 for (A, p, v) in pge11
                    if (A, p) not in PRED_V2 and (A, p) not in PRED_VGE3)
    lowp.sort(key=lambda z: (z[1], z[0]))
    v_counts = {}
    for (A, p, v) in pge11:
        v_counts[str(v)] = v_counts.get(str(v), 0) + 1
    v_counts = {k: v_counts[k] for k in sorted(v_counts, key=int)}
    vge3_list = sorted([[A, p, v] for (A, p), v in vge3_pge11.items()],
                       key=lambda z: (z[1], z[0]))
    all_vge3_list = sorted([[e["A"], e["p"], e["max_vp"]] for e in entries if e["max_vp"] >= 3],
                           key=lambda z: (z[1], z[0]))
    universal_ok = (univ_present == univ_expected and clean_bad == 0)
    clauses = {
        "a_inrange_exception_sets": sets_match,
        "b_big_cells": big_ok,
        "c_controls": controls_ok,
        "d_valuation_pattern": v2_match and vge3_match and others_ok,
    }
    h_ok = all(clauses.values()) and universal_ok and deg_set_ok
    n_deg = sum(1 for r in rows if r[2] == "D")
    summary = {
        "schema": "ecdlp.t2069.result/1",
        "ok": True,
        "A_values": S,
        "big_prime_count": len(BIG_PRIMES),
        "big_cell_count": len(BIG),
        "cells": {
            "total": len(rows),
            "grid": sum(1 for r in rows if r[2] in ("G", "D")),
            "grid_nondeg": sum(1 for r in rows if r[2] == "G"),
            "grid_deg": n_deg,
            "big": sum(1 for r in rows if r[2] == "H"),
            "controls": sum(1 for r in rows if r[2] == "C"),
            "nondeg_total": len(rows) - n_deg,
        },
        "field_degree_counts": deg_all,
        "grid_nondeg_degree_counts": deg_grid,
        "max_field_degree": max(r[3] for r in rows),
        "degenerate_rows": deg_rows,
        "degenerate_expected_match": deg_set_ok,
        "c2_matches_char0": {"nondeg": c2_nondeg, "degenerate": c2_deg},
        "c3_matches_char0_nondeg": c3_match_nondeg,
        "c3_deviates_char0_nondeg": c3_dev_nondeg,
        "exception_cells_grid": sum(1 for e in entries if e["scope"] == "grid"),
        "exception_cells_big": sum(1 for e in entries if e["scope"] == "big"),
        "exception_table_cells": len(entries),
        "exception_table_pairs": sum(len(e["pairs"]) for e in entries),
        "exception_table_extra_pairs": sum(e["extra_count"] for e in entries),
        "exception_primes_by_A": found_sets,
        "exception_sets_match_pred_a": sets_match,
        "big_cells_ok": big_ok,
        "big_results": big_results,
        "universal_cells": univ_cells,
        "universal_pairs_expected": univ_expected,
        "universal_pairs_present": univ_present,
        "universal_pairs_lost": univ_expected - univ_present,
        "clean_cells_bad": clean_bad,
        "universal_ok": universal_ok,
        "controls_extra_pairs": controls_extra,
        "controls_ok": controls_ok,
        "max_vp_p_ge_11": v_counts,
        "vp2_cells_match": v2_match,
        "vp_ge3_cells_match": vge3_match,
        "vp_ge3_cells_p_ge_11": vge3_list,
        "vp_ge3_cells_all": all_vge3_list,
        "vp_p_ge_11_others_all_1": others_ok,
        "vp_p_lt_11_cells": lowp,
        "H_clauses": clauses,
        "H_verdict": "supports" if h_ok else "refutes",
        "no_sub_sqrt_claim": True,
    }
    return summary


def write_outputs(data, entries, summary, out_dir="."):
    import os
    rows_obj = {
        "schema": "ecdlp.t2069.rows/1",
        "cols": ["p", "A", "kind", "d", "m", "mod_low", "g", "c2", "c3"],
        "A_values": S,
        "primes_5_200": data["primes"],
        "big_cells": [list(x) for x in BIG],
        "big_primes": BIG_PRIMES,
        "controls": CONTROLS,
        "rows": data["rows"],
    }
    exc_obj = {
        "schema": "ecdlp.t2069.exceptions/1",
        "note": "pairs [a,b,resultant,v_p,is_universal]; universal resultant=0",
        "entries": entries,
    }
    with open(os.path.join(out_dir, "rows_t2069.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(rows_obj, f, separators=(",", ":"), sort_keys=True)
        f.write("\n")
    with open(os.path.join(out_dir, "exceptions_t2069.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(exc_obj, f, separators=(",", ":"), sort_keys=True)
        f.write("\n")
    with open(os.path.join(out_dir, "results_t2069.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(summary, f, separators=(",", ":"), sort_keys=True)
        f.write("\n")


if __name__ == "__main__":
    data = build_all()
    entries = make_exception_table(data["rows"], data["diags"])
    summary = make_summary(data, entries)
    write_outputs(data, entries, summary, ".")
    print(json.dumps(summary, separators=(",", ":"), sort_keys=True))
    print("census: cells=%d sec=%.2f" % (len(data["rows"]), time.time() - data["t0"]),
          file=sys.stderr)
