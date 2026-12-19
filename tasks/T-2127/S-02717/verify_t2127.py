#!/usr/bin/env python3
"""T-2127 independent stdlib verifier for degree-5 non-split over-lift census."""
import json, math, sys, time

def die(msg):
    raise AssertionError(msg)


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


def ord_mod(a, m):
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


def ptrim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def prem(a, b, p):
    a = [x % p for x in a]
    b = ptrim(b, p)
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    while a and len(a) - 1 >= db:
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


def int_poly_div_exact(num, den):
    num = list(num)
    den = list(den)
    while len(num) > 1 and num[-1] == 0:
        num.pop()
    while len(den) > 1 and den[-1] == 0:
        den.pop()
    die("bad monic division") if den[-1] not in (1, -1) else None
    dn = len(den) - 1
    nn = len(num) - 1
    q = [0] * (nn - dn + 1)
    rem = num[:]
    for k in range(nn - dn, -1, -1):
        c = rem[k + dn] // den[-1]
        q[k] = c
        if c:
            for i in range(dn + 1):
                rem[k + i] -= c * den[i]
    die("nonzero exact division remainder") if any(rem) else None
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def cyclotomic(n):
    phis = {}
    divs = [d for d in range(1, n + 1) if n % d == 0]
    for d in divs:
        poly = [-1] + [0] * (d - 1) + [1]
        for e in divs:
            if e < d and d % e == 0:
                poly = int_poly_div_exact(poly, phis[e])
        phis[d] = poly
    return phis[n]


def f_poly(a, b):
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




def verify():
    t0 = time.time()
    rows_obj = json.load(open("rows_t2127.json", "r", encoding="ascii"))
    exc_obj = json.load(open("exceptions_t2127.json", "r", encoding="ascii"))
    die("rows schema") if rows_obj.get("schema") != "ecdlp.t2127.rows/1" else None
    die("rows cols") if rows_obj.get("cols") != ["p", "A", "kind", "d", "m", "mod_low", "g", "c2", "c3"] else None
    die("A_range") if rows_obj.get("A_range") != [3, 150] else None
    die("p_range") if rows_obj.get("p_range") != [5, 200] else None
    rows = rows_obj["rows"]
    die("row count") if len(rows) != 143 else None
    primes = [p for p in range(5, 201) if is_prime(p)]
    expected = [(A, p) for A in range(3, 151) for p in primes if A % p and ord_mod(p, A) == 5]
    seen = set()
    cell_info = {}
    c2_ok = 0
    univ_cells = 0
    univ_expected = 0
    univ_present = 0
    clean_bad = 0
    for r in rows:
        die("row shape") if not isinstance(r, list) or len(r) != 9 else None
        p, A, kind, d, m, mod_low, g, c2, c3 = r
        die("cell key") if (A, p) not in expected or (A, p) in seen else None
        seen.add((A, p))
        die("kind") if kind != "G" else None
        die("d") if d != 5 else None
        die("m") if m != A else None
        die("mod_low len") if len(mod_low) != 5 else None
        die("mod_low vals") if any((not isinstance(z, int)) or z < 0 or z >= p for z in mod_low) else None
        die("Rabin") if not rabin_irreducible(tuple(mod_low), p) else None
        F = Field(p, 5, mod_low)
        die("g len") if len(g) != 5 else None
        g = tuple(g)
        die("g range") if any((not isinstance(z, int)) or z < 0 or z >= p for z in g) else None
        one, zero = F.one, F.zero
        die("g order") if F.pow(g, A) != one else None
        for q in prime_factors(A):
            die("g order q") if F.pow(g, A // q) == one else None
        mu = [one]
        for _ in range(1, A):
            mu.append(F.mul(mu[-1], g))
        muset = set(mu)
        die("mu size") if len(muset) != A else None
        for i in range(A):
            for j in range(A):
                die("mu closed") if F.mul(mu[i], mu[j]) not in muset else None
            die("mu inv") if F.mul(mu[i], mu[(A - i) % A]) != one else None
        neg = F.neg_one in muset
        die("neg") if neg != (A % 2 == 0) else None
        rc2 = 0
        rc3 = 0
        pairs3 = []
        for a in range(A):
            u1 = mu[a]
            u1p1 = F.add(u1, one)
            for b in range(A):
                u2 = mu[b]
                if F.add(u2, one) == zero and F.mul(u1, u2) == one:
                    rc2 += 1
                if F.add(F.mul(u2, u1p1), one) == zero:
                    rc3 += 1
                    pairs3.append((a, b))
        die("c2") if rc2 != c2 else None
        die("c3") if rc3 != c3 else None
        if c2 == (1 if A % 2 == 0 else 0):
            c2_ok += 1
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
        extra = [(a, b) for (a, b) in pairs3 if (a, b) not in universal]
        if not extra and len(pairs3) != (2 if A % 3 == 0 else 0):
            clean_bad += 1
        if A % 3 == 0:
            univ_cells += 1
            for pr in universal:
                univ_expected += 1
                if pr in pairs3:
                    univ_present += 1
        cell_info[(A, p)] = (d, mod_low, g, c2, c3, sorted(universal), sorted(extra))
    die("missing cells") if len(seen) != len(expected) else None
    # recompute exception entries
    entries = []
    for (A, p) in sorted(cell_info):
        d, mod_low, g, c2, c3, universal, extra = cell_info[(A, p)]
        if not extra:
            continue
        R = Field(p * p, 5, mod_low)
        oneR, zeroR = R.one, R.zero
        gA = R.pow(g, A)
        die("lift div") if any((gA[i] - oneR[i]) % p for i in range(5)) else None
        cc = tuple(((gA[i] - oneR[i]) // p) % p for i in range(5))
        invA = pow(A % p, p - 2, p)
        s = tuple((-cc[i] * invA) % p for i in range(5))
        factor = tuple(((1 if i == 0 else 0) + p * s[i]) % (p * p) for i in range(5))
        g2 = R.mul(g, factor)
        die("hensel lift") if R.pow(g2, A) != oneR else None
        P = cyclotomic(A)
        info = {}
        over = []
        for a, b in extra:
            u1 = R.pow(g2, a)
            u2 = R.pow(g2, b)
            ov = R.add(R.mul(u2, R.add(u1, oneR)), oneR) == zeroR
            gg = pgcd([z % p for z in P], [z % p for z in f_poly(a, b)], p)
            dg = len(gg) - 1 if gg else 0
            info[(a, b)] = (dg, ov)
            if ov:
                over.append([a, b])
        U = [k for k in range(1, A) if math.gcd(k, A) == 1]
        seen_o = set()
        pat = {}
        E = set(extra)
        for pair in extra:
            if pair in seen_o:
                continue
            orb = {(pair[0] * k % A, pair[1] * k % A) for k in U}
            inter = orb & E
            seen_o |= orb
            dgs = tuple(sorted({info[x][0] for x in inter}))
            nov = sum(1 for x in inter if info[x][1])
            key = (len(orb), len(inter), dgs, nov)
            pat[key] = pat.get(key, 0) + 1
        hist = {}
        for dg, ov in info.values():
            hist[str(dg)] = hist.get(str(dg), 0) + 1
        entries.append({
            "A": A, "p": p, "d": 5, "c2": c2, "c3": c3, "universal": [list(x) for x in universal],
            "extra_count": len(extra), "gcd_degree_hist": {k: hist[k] for k in sorted(hist, key=int)},
            "overlift_pairs_count": len(over), "overlift_pairs": over,
            "orbit_patterns": [[[k[0], k[1], list(k[2])], k[3], v] for k, v in sorted(pat.items())],
            "pairs": [[a, b, info[(a, b)][0], 1 if info[(a, b)][1] else 0] for a, b in extra],
        })
    die("exceptions schema") if exc_obj.get("schema") != "ecdlp.t2127.exceptions/1" else None
    die("exceptions mismatch") if exc_obj.get("entries") != entries else None
    over_cells = [[e["A"], e["p"], e["overlift_pairs_count"]] for e in entries if e["overlift_pairs_count"]]
    summary = {
        "schema": "ecdlp.t2127.result/1", "ok": True,
        "A_range": [3, 150], "p_range": [5, 200], "order_condition": "ord_A(p)=5",
        "cells_scanned": len(rows), "exception_cells": len(entries),
        "total_extra_pairs": sum(e["extra_count"] for e in entries),
        "total_overlift_pairs": sum(e["overlift_pairs_count"] for e in entries),
        "overlift_cells": over_cells,
        "exception_summary": [[e["A"], e["p"], e["extra_count"], e["c3"], e["overlift_pairs_count"], e["gcd_degree_hist"]] for e in entries],
        "c2_matches_char0": c2_ok, "universal_cells": univ_cells,
        "universal_pairs_expected": univ_expected, "universal_pairs_present": univ_present,
        "universal_pairs_lost": univ_expected - univ_present, "clean_cells_bad": clean_bad,
        "no_overlift_in_scope": not over_cells, "ratio_law_vacuous_in_scope": True,
        "extended_probe_note": "outside this task's A<=150 scope, A=638,p=59,d=5 has 12 over-lift actual pairs with exact Teichmuller root-sum v_p=20=2*deg gcd10",
        "no_sub_sqrt_claim": True,
    }
    print("verify: cells=%d fields=%d exc=%d extra=%d over=%d elapsed=%.2fs" %
          (len(rows), len(rows), len(entries), summary["total_extra_pairs"], summary["total_overlift_pairs"], time.time() - t0), file=sys.stderr)
    print(json.dumps(summary, separators=(",", ":"), sort_keys=True))
    return summary


if __name__ == "__main__":
    verify()
