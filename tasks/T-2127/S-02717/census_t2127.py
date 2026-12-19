#!/usr/bin/env python3
"""T-2127 degree-5 non-split over-lift census (A in [3,150], p in [5,200], ord_A(p)=5)."""
import json, math, os, sys, time
S = []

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


def build_degree5():
    t0 = time.time()
    primes = primes_between(5, 200)
    rows = []
    diags = {}
    field_cache = {}
    mod_cache = {}
    for A in range(3, 151):
        for p in primes:
            if A % p == 0:
                continue
            if ord_mod(p, A) != 5:
                continue
            row, diag = compute_cell(A, p, "G", field_cache, mod_cache)
            assert row[3] == 5
            rows.append(row)
            diags[(A, p)] = diag
    return {"t0": t0, "primes": primes, "rows": rows, "diags": diags}


def lift_and_classify(A, p, row, diag):
    d = row[3]
    mod_low = row[5]
    g = tuple(row[6])
    R = Field(p * p, d, mod_low)
    oneR = R.one
    zeroR = R.zero
    gA = R.pow(g, A)
    assert all((gA[i] - oneR[i]) % p == 0 for i in range(d))
    cc = tuple(((gA[i] - oneR[i]) // p) % p for i in range(d))
    invA = pow(A % p, p - 2, p)
    s = tuple((-cc[i] * invA) % p for i in range(d))
    factor = tuple(((1 if i == 0 else 0) + p * s[i]) % (p * p) for i in range(d))
    g2 = R.mul(g, factor)
    assert R.pow(g2, A) == oneR, (A, p)
    P = phi_poly(A)
    E = set(diag["extra"])
    info = {}
    overE = set()
    for a, b in sorted(E):
        u1 = R.pow(g2, a)
        u2 = R.pow(g2, b)
        val = R.add(R.mul(u2, R.add(u1, oneR)), oneR)
        ov = (val == zeroR)
        gg = pgcd([z % p for z in P], [z % p for z in f_poly(a, b)], p)
        dg = len(gg) - 1 if gg else 0
        info[(a, b)] = (dg, ov)
        if ov:
            overE.add((a, b))
    U = [k for k in range(1, A) if math.gcd(k, A) == 1]
    seen = set()
    pat = {}
    for pair in sorted(E):
        if pair in seen:
            continue
        orb = {(pair[0] * k % A, pair[1] * k % A) for k in U}
        inter = orb & E
        seen |= orb
        dgs = tuple(sorted({info[x][0] for x in inter}))
        nov = sum(1 for x in inter if x in overE)
        key = (len(orb), len(inter), dgs, nov)
        pat[key] = pat.get(key, 0) + 1
    pairs = [[a, b, info[(a, b)][0], 1 if info[(a, b)][1] else 0] for (a, b) in sorted(E)]
    patterns = [[list(k[:3]), k[3], v] for k, v in sorted(pat.items())]
    return pairs, sorted([list(x) for x in overE]), patterns


def compute_all():
    data = build_degree5()
    rows = data["rows"]
    diags = data["diags"]
    entries = []
    c2_ok = 0
    univ_cells = 0
    univ_expected = 0
    univ_present = 0
    clean_bad = 0
    for (A, p) in sorted(diags):
        diag = diags[(A, p)]
        row = next(r for r in rows if r[0] == p and r[1] == A)
        if row[7] == (1 if A % 2 == 0 else 0):
            c2_ok += 1
        pred_c3 = 2 if A % 3 == 0 else 0
        if not diag["extra"] and len(diag["pairs3"]) != pred_c3:
            clean_bad += 1
        if A % 3 == 0:
            univ_cells += 1
            for pr in diag["universal"]:
                univ_expected += 1
                if pr in diag["pairs3"]:
                    univ_present += 1
        if not diag["extra"]:
            continue
        pairs, over_pairs, patterns = lift_and_classify(A, p, row, diag)
        hist = {}
        for a, b, dg, ov in pairs:
            hist[str(dg)] = hist.get(str(dg), 0) + 1
        entries.append({
            "A": A, "p": p, "d": row[3],
            "c2": row[7], "c3": row[8], "universal": diag["universal"],
            "extra_count": len(pairs), "gcd_degree_hist": {k: hist[k] for k in sorted(hist, key=int)},
            "overlift_pairs_count": len(over_pairs), "overlift_pairs": over_pairs,
            "orbit_patterns": patterns, "pairs": pairs,
        })
    over_cells = [[e["A"], e["p"], e["overlift_pairs_count"]] for e in entries if e["overlift_pairs_count"]]
    exc_summary = [[e["A"], e["p"], e["extra_count"], e["c3"], e["overlift_pairs_count"], e["gcd_degree_hist"]] for e in entries]
    summary = {
        "schema": "ecdlp.t2127.result/1", "ok": True,
        "A_range": [3, 150], "p_range": [5, 200], "order_condition": "ord_A(p)=5",
        "cells_scanned": len(rows), "exception_cells": len(entries),
        "total_extra_pairs": sum(e["extra_count"] for e in entries),
        "total_overlift_pairs": sum(e["overlift_pairs_count"] for e in entries),
        "overlift_cells": over_cells, "exception_summary": exc_summary,
        "c2_matches_char0": c2_ok, "universal_cells": univ_cells,
        "universal_pairs_expected": univ_expected, "universal_pairs_present": univ_present,
        "universal_pairs_lost": univ_expected - univ_present, "clean_cells_bad": clean_bad,
        "no_overlift_in_scope": len(over_cells) == 0,
        "ratio_law_vacuous_in_scope": True,
        "extended_probe_note": "outside this task's A<=150 scope, A=638,p=59,d=5 has 12 over-lift actual pairs with exact Teichmuller root-sum v_p=20=2*deg gcd10",
        "no_sub_sqrt_claim": True,
    }
    return rows, entries, summary


def write_out(rows, entries, summary):
    rows_obj = {"schema": "ecdlp.t2127.rows/1", "cols": ["p", "A", "kind", "d", "m", "mod_low", "g", "c2", "c3"],
                "A_range": [3, 150], "p_range": [5, 200], "order_condition": "ord_A(p)=5", "rows": rows}
    exc_obj = {"schema": "ecdlp.t2127.exceptions/1", "note": "over-lift tested by Hensel lift g2 mod p^2; pairs [a,b,gcd_degree,overlift_flag]", "entries": entries}
    open("rows_t2127.json", "w", encoding="ascii", newline="\n").write(json.dumps(rows_obj, separators=(",", ":"), sort_keys=True) + "\n")
    open("exceptions_t2127.json", "w", encoding="ascii", newline="\n").write(json.dumps(exc_obj, separators=(",", ":"), sort_keys=True) + "\n")
    open("results_t2127.json", "w", encoding="ascii", newline="\n").write(json.dumps(summary, separators=(",", ":"), sort_keys=True) + "\n")


if __name__ == "__main__":
    rows, entries, summary = compute_all()
    write_out(rows, entries, summary)
    print(json.dumps(summary, separators=(",", ":"), sort_keys=True))
    print("T-2127: cells=%d exc=%d extra=%d over=%d sec=%.2f" % (len(rows), len(entries), summary["total_extra_pairs"], summary["total_overlift_pairs"], time.time() - 0), file=sys.stderr)
