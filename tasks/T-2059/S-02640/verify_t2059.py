#!/usr/bin/env python3
"""T-2059 independent stdlib-only verifier.

Reads only shipped rows_t2059.json and exceptions_t2059.json, re-certifies every
field with Rabin's test, every root order and mu_A structure, every exhaustive
close2/close3 count, every shipped resultant and p-adic valuation, the full H
flags, and the degenerate p|A rows.  Last stdout line is the compact JSON result
matching reproduce.expected.
"""
import json
import sys
import time

S = [5, 7, 9, 10, 14, 15, 16, 18, 20, 21, 22, 24]
ABOVE = [(24, 241), (16, 257), (15, 331), (22, 683), (21, 5419)]
CONTROLS = [211, 223, 227, 229, 233]
PRED_EXC = {
    5: [11], 7: [43], 9: [19], 10: [11, 31], 14: [29, 43, 127],
    15: [11, 31], 16: [5, 7, 17], 18: [7, 19, 37, 73],
    20: [11, 31, 41, 61], 21: [13, 43, 127],
    22: [23, 67, 89, 199], 24: [5, 7, 13, 17, 73],
}
PRED_V2 = {(15, 11), (16, 17), (20, 11), (20, 31),
           (21, 13), (21, 43), (24, 13), (24, 17)}
PRED_ABOVE_C3 = {(15, 331): 5, (21, 5419): 5, (24, 241): 5,
                 (16, 257): 3, (22, 683): 3}
DEGENERATE_EXPECTED = {(10, 5), (15, 5), (20, 5), (5, 5),
                       (7, 7), (14, 7), (21, 7), (22, 11)}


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
    with open("rows_t2059.json", "r", encoding="utf-8") as fh:
        rows_obj = json.load(fh)
    with open("exceptions_t2059.json", "r", encoding="utf-8") as fh:
        exc_obj = json.load(fh)
    die("rows schema") if rows_obj.get("schema") != "ecdlp.t2059.rows/1" else None
    die("rows cols") if rows_obj.get("cols") != ["p", "A", "kind", "d", "m", "mod_low", "g", "c2", "c3"] else None
    primes = [p for p in range(5, 201) if is_prime(p)]
    die("A_values") if rows_obj.get("A_values") != S else None
    die("primes_5_200") if rows_obj.get("primes_5_200") != primes else None
    die("above_200") if rows_obj.get("above_200") != [list(x) for x in ABOVE] else None
    die("controls") if rows_obj.get("controls") != CONTROLS else None
    rows = rows_obj.get("rows")
    die("rows count") if len(rows) != 593 else None
    # expected schedule
    expected = []
    for A in S:
        for p in primes:
            expected.append((p, A, "D" if A % p == 0 else "G"))
    for A, p in ABOVE:
        expected.append((p, A, "H"))
    for p in CONTROLS:
        for A in S:
            expected.append((p, A, "C"))
    die("expected cell count") if len(expected) != 593 else None
    seen = set()
    for r in rows:
        die("row len") if not isinstance(r, list) or len(r) != 9 else None
        key = (r[0], r[1], r[2])
        die("duplicate/unknown cell %r" % (key,)) if key in seen or key not in set(expected) else None
        seen.add(key)
    die("missing cells") if len(seen) != len(expected) else None

    field_cache = {}
    rabin_cache = {}
    phi_cache = {}
    deg_all = {}
    deg_grid = {}
    a22_d10 = []
    a22_d5 = 0
    c2_nondeg = 0
    c2_deg = 0
    c3_match = 0
    c3_dev = 0
    univ_cells = 0
    univ_expected = 0
    univ_present = 0
    lost_univ = 0
    clean_extra = 0
    controls_extra = 0
    deg_rows = []
    found_sets = {A: [] for A in S}
    cell_info = []  # (p,A,kind,pairs3,extra,universal)
    max_degree = 0
    c2_total_bad = 0
    for r in rows:
        p, A, kind, d, m, mod_low, g, c2, c3 = r
        die("kind") if kind not in ("G", "D", "H", "C") else None
        die("A") if A not in S else None
        die("p") if not is_prime(p) else None
        if kind in ("G", "D"):
            die("grid p range") if not (5 <= p <= 200) else None
            die("grid kind") if kind != ("D" if A % p == 0 else "G") else None
        elif kind == "H":
            die("above cell") if (A, p) not in ABOVE else None
        else:
            die("control cell") if p not in CONTROLS else None
        # expected root order and field degree
        if kind == "D":
            mm = A
            while mm % p == 0:
                mm //= p
            die("deg m") if m != mm else None
            exp_d = 1 if mm == 1 else ord_mod(p, mm)
        else:
            die("nondeg p|A") if A % p == 0 else None
            die("nondeg m") if m != A else None
            exp_d = ord_mod(p, A)
        die("field degree %r" % ((p, A),)) if d != exp_d else None
        die("d range") if not (1 <= d <= 10) else None
        max_degree = max(max_degree, d)
        deg_all[str(d)] = deg_all.get(str(d), 0) + 1
        if kind == "G":
            deg_grid[str(d)] = deg_grid.get(str(d), 0) + 1
            if A == 22 and d == 10:
                a22_d10.append(p)
            if A == 22 and d == 5:
                a22_d5 += 1
        # field definition and Rabin certificate
        if d == 1:
            die("mod_low d1") if mod_low != [] else None
        else:
            die("mod_low len") if len(mod_low) != d else None
            die("mod_low range") if any((not isinstance(z, int)) or z < 0 or z >= p for z in mod_low) else None
        mkey = (p, d, tuple(mod_low))
        if mkey not in rabin_cache:
            rabin_cache[mkey] = rabin_irreducible(tuple(mod_low), p) if d > 1 else True
        die("Rabin irreducibility %r" % (mkey,)) if not rabin_cache[mkey] else None
        if mkey not in field_cache:
            field_cache[mkey] = Field(p, d, mod_low)
        field = field_cache[mkey]
        die("g len") if len(g) != d else None
        die("g range") if any((not isinstance(z, int)) or z < 0 or z >= p for z in g) else None
        g = tuple(g)
        one = field.one
        zero = field.zero
        # exact order m
        die("g^m != 1") if field.pow(g, m) != one else None
        if m == 1:
            die("g != 1 for m=1") if g != one else None
        else:
            for q in prime_factors(m):
                die("g order too small") if field.pow(g, m // q) == one else None
        # build mu
        mu = [one]
        for _ in range(1, m):
            mu.append(field.mul(mu[-1], g))
        muset = set(mu)
        die("mu size") if len(muset) != m else None
        die("one not in mu") if one not in muset else None
        for i in range(m):
            ui = mu[i]
            for j in range(m):
                die("mu not closed") if field.mul(ui, mu[j]) not in muset else None
            die("mu inverse") if field.mul(ui, mu[(m - i) % m]) != one else None
        neg_present = field.neg_one in muset
        die("minus one membership m") if neg_present != (m % 2 == 0) else None
        die("minus one membership A") if neg_present != (A % 2 == 0) else None
        # exhaustive close2/close3
        rc2 = 0
        rc3 = 0
        pairs3 = []
        for a in range(m):
            u1 = mu[a]
            u1p1 = field.add(u1, one)
            for b in range(m):
                u2 = mu[b]
                if field.mul(u1, u2) == one and field.add(u2, one) == zero:
                    rc2 += 1
                if field.add(field.mul(u2, u1p1), one) == zero:
                    rc3 += 1
                    pairs3.append((a, b))
        die("c2 mismatch %r" % ((p, A),)) if rc2 != c2 else None
        die("c3 mismatch %r" % ((p, A),)) if rc3 != c3 else None
        die("c2 not char0") if c2 != (1 if A % 2 == 0 else 0) else None
        pairs3.sort()
        if kind == "D":
            c2_deg += 1
            deg_rows.append([p, A, m, d, c2, c3, len(pairs3)])
            cell_info.append((p, A, kind, pairs3, [], set()))
            continue
        c2_nondeg += 1
        c3_pred = 2 if A % 3 == 0 else 0
        if c3 == c3_pred:
            c3_match += 1
        else:
            c3_dev += 1
        universal = set()
        if A % 3 == 0:
            universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
        extra = [(a, b) for (a, b) in pairs3 if (a, b) not in universal]
        if extra:
            if kind == "C":
                controls_extra += 1
            if kind == "G":
                found_sets[A].append(p)
        else:
            if len(pairs3) != c3_pred:
                clean_extra += 1
        if A % 3 == 0:
            univ_cells += 1
            for pr in universal:
                univ_expected += 1
                if pr in pairs3:
                    univ_present += 1
                else:
                    lost_univ += 1
        cell_info.append((p, A, kind, pairs3, extra, universal))
    # degenerate must be exactly the prescribed eight cells
    got_deg = {(r[1], r[0]) for r in rows if r[2] == "D"}
    die("degenerate set") if got_deg != DEGENERATE_EXPECTED else None
    deg_rows.sort(key=lambda z: (z[0], z[1]))
    for A in S:
        found_sets[A].sort()
    pred_sets = {A: sorted(PRED_EXC[A]) for A in S}
    sets_match = (found_sets == pred_sets)
    # exception table recomputation
    entries = []
    resultant_count = 0
    for (p, A, kind, pairs3, extra, universal) in sorted(cell_info, key=lambda z: (z[1], z[0])):
        if kind not in ("G", "H") or not extra:
            continue
        if A not in phi_cache:
            phi_cache[A] = cyclotomic(A)
        P = phi_cache[A]
        pairs = []
        max_v = 0
        for (a, b) in pairs3:
            R = resultant_int(P, f_poly(a, b))
            resultant_count += 1
            if (a, b) in universal:
                die("universal resultant != 0") if R != 0 else None
                pairs.append([a, b, 0, None, 1])
            else:
                die("extra resultant zero") if R == 0 else None
                die("extra resultant not divisible by p") if R % p != 0 else None
                v = vp(R, p)
                max_v = max(max_v, v)
                pairs.append([a, b, R, v, 0])
        pred_c2 = 1 if A % 2 == 0 else 0
        pred_c3 = 2 if A % 3 == 0 else 0
        entries.append({
            "A": A, "p": p,
            "scope": "grid" if kind == "G" else "above200",
            "pred_c2": pred_c2, "c2": pred_c2,
            "pred_c3": pred_c3, "c3": len(pairs3),
            "extra_count": len(extra), "max_vp": max_v,
            "pairs": pairs,
        })
    die("exceptions schema") if exc_obj.get("schema") != "ecdlp.t2059.exceptions/1" else None
    die("exception table mismatch") if exc_obj.get("entries") != entries else None
    # above-200 H clause
    above_ok = True
    above_c3 = []
    for A, p in sorted(ABOVE):
        info = [z for z in cell_info if z[0] == p and z[1] == A and z[2] == "H"][0]
        pairs3, extra = info[3], info[4]
        e = [x for x in entries if x["A"] == A and x["p"] == p]
        above_c3.append([A, p, len(pairs3)])
        if len(pairs3) != PRED_ABOVE_C3[(A, p)] or len(extra) != 3:
            above_ok = False
        if not e:
            above_ok = False
        else:
            for pair in e[0]["pairs"]:
                if pair[4] == 0:
                    if not (abs(pair[2]) == p and pair[3] == 1):
                        above_ok = False
    controls_ok = (controls_extra == 0)
    # valuation pattern
    pge11 = []
    vp_ge3 = []
    for e in entries:
        if e["max_vp"] >= 3:
            vp_ge3.append([e["A"], e["p"]])
        if e["p"] >= 11:
            pge11.append((e["A"], e["p"], e["max_vp"]))
    vp2 = {(A, p) for (A, p, v) in pge11 if v == 2}
    v2_match = (vp2 == PRED_V2)
    others_ok = all(v == 1 for (A, p, v) in pge11 if (A, p) not in PRED_V2)
    vp_ge3_only_5_7 = all(p in (5, 7) for (A, p) in vp_ge3)
    v_counts = {}
    for (A, p, v) in pge11:
        v_counts[str(v)] = v_counts.get(str(v), 0) + 1
    v_counts = {k: v_counts[k] for k in sorted(v_counts, key=int)}
    vp_ge3.sort(key=lambda z: (z[1], z[0]))
    clauses = {
        "a_exception_sets": sets_match,
        "b_above200": above_ok,
        "c_controls": controls_ok,
        "valuation_pattern": v2_match and others_ok and vp_ge3_only_5_7,
        "no_lost_universal": (univ_present == univ_expected and clean_extra == 0),
    }
    h_ok = all(clauses.values())
    # reconstruct summary exactly as census_t2059.py make_summary
    deg_all = {k: deg_all[k] for k in sorted(deg_all, key=int)}
    deg_grid = {k: deg_grid[k] for k in sorted(deg_grid, key=int)}
    a22_d10.sort()
    # category cell counts from expected kinds
    n_total = len(rows)
    n_grid = sum(1 for r in rows if r[2] in ("G", "D"))
    n_grid_nondeg = sum(1 for r in rows if r[2] == "G")
    n_deg = sum(1 for r in rows if r[2] == "D")
    n_above = sum(1 for r in rows if r[2] == "H")
    n_controls = sum(1 for r in rows if r[2] == "C")
    result = {
        "schema": "ecdlp.t2059.result/1",
        "ok": True,
        "A_values": S,
        "cells": {
            "total": n_total,
            "grid": n_grid,
            "grid_nondeg": n_grid_nondeg,
            "grid_deg": n_deg,
            "above200": n_above,
            "controls": n_controls,
            "nondeg_total": n_total - n_deg,
        },
        "field_degree_counts": deg_all,
        "grid_nondeg_degree_counts": deg_grid,
        "max_field_degree": max_degree,
        "A22_grid_d10_primes": a22_d10,
        "A22_grid_d5_count": a22_d5,
        "criterion_d_le_6_literal": max_degree <= 6,
        "degenerate_rows": deg_rows,
        "c2_matches_char0": {"nondeg": c2_nondeg, "degenerate": c2_deg},
        "c3_matches_char0_nondeg": c3_match,
        "c3_deviates_char0_nondeg": c3_dev,
        "exception_cells_grid": sum(1 for e in entries if e["scope"] == "grid"),
        "exception_cells_above200": sum(1 for e in entries if e["scope"] == "above200"),
        "exception_table_cells": len(entries),
        "exception_table_pairs": sum(len(e["pairs"]) for e in entries),
        "exception_table_extra_pairs": sum(e["extra_count"] for e in entries),
        "exception_primes_by_A": found_sets,
        "exception_sets_match_pred_a": sets_match,
        "universal_cells": univ_cells,
        "universal_pairs_expected": univ_expected,
        "universal_pairs_present": univ_present,
        "universal_pairs_lost": lost_univ,
        "clean_cells_extra": clean_extra,
        "above200_c3": above_c3,
        "above200_ok": above_ok,
        "controls_extra_pairs": controls_extra,
        "controls_ok": controls_ok,
        "max_vp_p_ge_11": v_counts,
        "vp2_cells_match": v2_match,
        "vp_p_ge_11_others_all_1": others_ok,
        "vp_ge3_cells": vp_ge3,
        "vp_ge3_only_p_5_7": vp_ge3_only_5_7,
        "H_clauses": clauses,
        "H_verdict": "supports" if h_ok else "refutes",
        "no_sub_sqrt_claim": True,
    }
    die("resultants checked != 276") if resultant_count != 276 else None
    print("verify: cells=%d fields=%d resultants=%d elapsed=%.2fs" %
          (len(rows), len(rabin_cache), resultant_count, time.time() - t0), file=sys.stderr)
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))
    return result


if __name__ == "__main__":
    verify()
