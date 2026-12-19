#!/usr/bin/env python3
"""Fresh stdlib verifier for T-2237 (reads only shipped rows_t2237.json).
Recomputes the root-GCD criterion for all A in [2,180] x 257 primes in [201,2000],
checks pre-registered block predictions for A in [161,180], certifies all 125
exception cells (ord, Rabin moduli, exact-order roots, mu_A closure/inverses,
close2/close3 pairs, universal/extra counts, Frobenius closure), recomputes
local/global split-witness tables and counterexamples, and prints/writes compact
results JSON (<6 KB). No peer code executed; uniform independent-unit
idealisation only.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
BLOCK_LO, BLOCK_HI = 161, 180
GLOBAL_HI = 180
P_LO, P_HI = 201, 2000

PRED_BLOCK_SETS = {161: [691, 829, 967, 1289, 1933],
 162: [271, 379, 433, 487, 757, 811, 919, 1297, 1459, 1621, 1783],
 163: [653, 919],
 164: [739, 821, 1231, 1559, 1723],
 165: [331, 397, 661, 683, 991, 1321, 1453, 1871],
 166: [499, 997, 1163, 1993],
 167: [],
 168: [211, 241, 281, 337, 349, 379, 421, 433, 449, 463, 547, 617, 673, 757, 953, 1009, 1093, 1427, 1429, 1933],
 169: [677],
 170: [239, 307, 409, 613, 1021, 1361, 1531, 1871],
 171: [229, 457, 571],
 172: [431, 1033, 1549, 1721],
 173: [347, 1039],
 174: [233, 349, 523, 1103, 1567, 1741],
 175: [211, 251, 281, 631, 701, 911, 1051, 1601],
 176: [241, 257, 263, 307, 353, 397, 593, 617, 683, 769, 881, 967, 1013, 1321, 1409],
 177: [709, 827, 1063],
 178: [1069],
 179: [359, 1433],
 180: [241, 271, 331, 421, 541, 601, 631, 661, 757, 811, 991, 1171, 1279, 1321, 1531, 1621, 1801]}
PRED_DGT1 = [[161, 691, 6],
 [161, 829, 6],
 [162, 271, 3],
 [162, 379, 3],
 [162, 433, 3],
 [162, 757, 3],
 [162, 919, 3],
 [163, 919, 3],
 [164, 739, 2],
 [164, 1231, 2],
 [164, 1559, 2],
 [164, 1723, 2],
 [165, 397, 4],
 [165, 683, 4],
 [165, 1453, 4],
 [165, 1871, 2],
 [168, 211, 2],
 [168, 241, 6],
 [168, 281, 2],
 [168, 349, 2],
 [168, 379, 2],
 [168, 421, 2],
 [168, 433, 2],
 [168, 449, 2],
 [168, 463, 2],
 [168, 547, 2],
 [168, 617, 2],
 [168, 757, 2],
 [168, 953, 2],
 [168, 1093, 2],
 [168, 1427, 2],
 [168, 1429, 2],
 [168, 1933, 2],
 [170, 239, 2],
 [170, 307, 4],
 [170, 409, 2],
 [170, 613, 4],
 [171, 229, 3],
 [171, 457, 3],
 [171, 571, 3],
 [172, 431, 2],
 [174, 233, 2],
 [174, 1103, 2],
 [175, 211, 5],
 [175, 251, 2],
 [175, 281, 5],
 [175, 631, 5],
 [175, 911, 5],
 [175, 1601, 6],
 [176, 241, 2],
 [176, 257, 5],
 [176, 263, 2],
 [176, 307, 4],
 [176, 397, 4],
 [176, 593, 2],
 [176, 617, 2],
 [176, 683, 4],
 [176, 769, 2],
 [176, 967, 2],
 [176, 1013, 4],
 [176, 1321, 2],
 [177, 827, 2],
 [180, 241, 3],
 [180, 271, 2],
 [180, 331, 6],
 [180, 421, 3],
 [180, 601, 3],
 [180, 631, 2],
 [180, 661, 3],
 [180, 757, 4],
 [180, 811, 2],
 [180, 991, 2],
 [180, 1171, 2],
 [180, 1279, 2],
 [180, 1321, 3],
 [180, 1531, 2]]


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


PRIMES = [p for p in range(P_LO + 1, P_HI + 1) if is_prime(p)]


def distinct_prime_factors(n):
    out = []; d = 2; t = n
    while d * d <= t:
        if t % d == 0:
            out.append(d)
            while t % d == 0: t //= d
        d += 1
    if t > 1: out.append(t)
    return out


def poly_trim(a):
    while a and a[-1] == 0: a.pop()
    return a


def poly_sub(a, b, p):
    n = max(len(a), len(b)); c = [0] * n
    for i in range(n):
        c[i] = ((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p
    return poly_trim(c)


def poly_mul(a, b, p):
    if not a or not b: return []
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj: c[i + j] = (c[i + j] + ai * bj) % p
    return poly_trim(c)


def poly_divmod(a, b, p):
    a = [x % p for x in a]; b = [x % p for x in b]
    poly_trim(a); poly_trim(b)
    if not b: raise ZeroDivisionError
    if len(a) < len(b): return [], a
    inv = pow(b[-1], -1, p); db = len(b) - 1
    q = [0] * (len(a) - len(b) + 1); r = a[:]
    while len(r) - 1 >= db:
        c = r[-1] * inv % p; sh = len(r) - 1 - db; q[sh] = c
        if c:
            for j in range(db + 1):
                r[sh + j] = (r[sh + j] - c * b[j]) % p
        while r and r[-1] == 0: r.pop()
    return poly_trim(q), r


def poly_mod(a, b, p):
    return poly_divmod(a, b, p)[1]


def poly_gcd(a, b, p):
    a = poly_trim([x % p for x in a]); b = poly_trim([x % p for x in b])
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv = pow(a[-1], -1, p)
        a = [(x * inv) % p for x in a]
    return a


def _poly_mod_fast(a, b, p):
    inv = pow(b[-1], -1, p); db = len(b) - 1; r = a[:]
    while len(r) - 1 >= db:
        c = r[-1] * inv % p; sh = len(r) - 1 - db
        if c:
            for j in range(db):
                r[sh + j] = (r[sh + j] - c * b[j]) % p
        r.pop()
        while r and r[-1] == 0: r.pop()
    return r


_BINOM_CACHE = {}
def gcd_degree_criterion(A, p):
    a = [p - 1] + [0] * (A - 1) + [1]
    bc = _BINOM_CACHE.get(A)
    if bc is None:
        bc = [math.comb(A, k) for k in range(A + 1)]
        _BINOM_CACHE[A] = bc
    b = [c % p for c in bc]
    b[0] = (b[0] - (1 if A % 2 == 0 else -1)) % p
    while b:
        a, b = b, _poly_mod_fast(a, b, p)
    return len(a) - 1


def poly_pow_mod(base, e, modpoly, p):
    res = [1]; b = poly_mod(base, modpoly, p)
    while e:
        if e & 1: res = poly_mod(poly_mul(res, b, p), modpoly, p)
        e >>= 1
        if e: b = poly_mod(poly_mul(b, b, p), modpoly, p)
    return res


def is_irreducible(h, p):
    h = [x % p for x in h]; d = len(h) - 1
    if d <= 0 or h[-1] % p != 1: return False
    if d == 1: return True
    x = [0, 1]; xp = x[:]
    for _ in range(d): xp = poly_pow_mod(xp, p, h, p)
    if poly_trim(xp[:]) != [0, 1]: return False
    for q in distinct_prime_factors(d):
        y = x[:]
        for _ in range(d // q): y = poly_pow_mod(y, p, h, p)
        g = poly_gcd(poly_sub(y, x, p), h, p)
        if len(g) - 1 != 0: return False
    return True


class Fq:
    def __init__(self, p, d, h=None):
        self.p = p; self.d = d
        if d == 1:
            self.h = None
        else:
            assert h is not None and len(h) == d + 1 and h[-1] % p == 1
            self.h = [x % p for x in h]
        self.zero = tuple([0] * d)
        self.one = tuple([1] + [0] * (d - 1))
        self.neg_one = tuple([p - 1] + [0] * (d - 1))

    def add(self, a, b):
        p = self.p
        return tuple((a[i] + b[i]) % p for i in range(self.d))

    def sub(self, a, b):
        p = self.p
        return tuple((a[i] - b[i]) % p for i in range(self.d))

    def neg(self, a):
        p = self.p
        return tuple((-a[i]) % p for i in range(self.d))

    def mul(self, a, b):
        p = self.p; d = self.d
        if d == 1: return ((a[0] * b[0]) % p,)
        c = [0] * (2 * d - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj: c[i + j] += ai * bj
        h = self.h
        for k in range(2 * d - 2, d - 1, -1):
            ck = c[k] % p
            if ck:
                for j in range(d): c[k - d + j] -= ck * h[j]
        return tuple(c[i] % p for i in range(d))

    def inv(self, a):
        p = self.p; d = self.d
        if all(x == 0 for x in a): raise ZeroDivisionError
        if d == 1: return (pow(a[0], -1, p),)
        r0 = self.h[:]; r1 = poly_trim([x % p for x in list(a)])
        t0 = []; t1 = [1]
        while r1:
            q, r2 = poly_divmod(r0, r1, p)
            r0, r1 = r1, r2
            t2 = poly_sub(t0, poly_mul(q, t1, p), p)
            t0, t1 = t1, t2
        if len(r0) != 1: raise ZeroDivisionError
        invc = pow(r0[0], -1, p)
        inv = poly_mod([(x * invc) % p for x in t0], self.h, p)
        inv = inv + [0] * (d - len(inv))
        return tuple(inv[:d])

    def pow(self, a, e):
        res = self.one; b = a
        while e:
            if e & 1: res = self.mul(res, b)
            e >>= 1
            if e: b = self.mul(b, b)
        return res


def ord_mod(p, A):
    x = p % A; d = 1
    while x != 1:
        x = (x * p) % A; d += 1
    return d


def verify_cell(cell):
    A = int(cell["A"]); p = int(cell["p"]); d = ord_mod(p, A)
    assert d == int(cell["d"]) and BLOCK_LO <= A <= BLOCK_HI and p in PRIMES
    if d == 1:
        assert cell["modulus"] is None
        F = Fq(p, 1)
    else:
        h = cell["modulus"]
        assert h is not None and len(h) == d + 1 and is_irreducible(h, p)
        F = Fq(p, d, h)
    g = tuple(cell["root"]); assert len(g) == d
    qs = distinct_prime_factors(A)
    assert F.pow(g, A) == F.one
    for q in qs: assert F.pow(g, A // q) != F.one
    ones = [v for v in g if v != 0]
    assert len(ones) > 0
    powers = []; cur = F.one
    for _ in range(A):
        powers.append(cur); cur = F.mul(cur, g)
    assert cur == F.one and len(set(powers)) == A
    idx = {v: i for i, v in enumerate(powers)}
    assert (F.neg_one in idx) == (A % 2 == 0)
    # full closure, inverse closure, exhaustive close2 enumeration
    close2 = []
    for a, u in enumerate(powers):
        iu = F.inv(u)
        assert iu == powers[(-a) % A] and iu in idx
        for b, v in enumerate(powers):
            prod = F.mul(u, v)
            assert prod in idx and prod == powers[(a + b) % A]
            if prod == F.one and v == F.neg_one:
                close2.append([a, b])
    assert len(close2) == int(cell["c2"])
    assert cell["close2"] == close2
    assert len(close2) == (1 if A % 2 == 0 else 0)
    if A % 2 == 0: assert close2 == [[A // 2, A // 2]]
    # independent close3 enumeration
    close3 = []
    for a, u1 in enumerate(powers):
        if u1 == F.neg_one: continue
        u2 = F.neg(F.inv(F.add(u1, F.one)))
        b = idx.get(u2)
        if b is not None:
            close3.append([a, b])
            assert F.add(F.mul(u2, F.add(u1, F.one)), F.one) == F.zero
    assert len(close3) == int(cell["c3"]) and cell["close3"] == close3
    univ = [[A // 3, A // 3], [2 * A // 3, 2 * A // 3]] if A % 3 == 0 else []
    assert cell["universal"] == univ
    c3set = {(a, b) for a, b in close3}
    for pair in univ: assert (pair[0], pair[1]) in c3set
    univset = {(a, b) for a, b in univ}
    extra = [[a, b] for a, b in close3 if (a, b) not in univset]
    assert cell["extra"] == extra and len(extra) == int(cell["extra_count"]) and len(extra) >= 1
    eset = {(a, b) for a, b in extra}
    for a, b in extra: assert ((a * p) % A, (b * p) % A) in eset
    return d


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2237.json"), encoding="ascii"))
    assert rows["task"] == "T-2237"
    # --- fresh criterion scan global A=2..180 ---
    gexc = {}
    for A in range(2, GLOBAL_HI + 1):
        thr = 2 if A % 3 == 0 else 0
        lst = []
        for p in PRIMES:
            if gcd_degree_criterion(A, p) > thr:
                lst.append(p)
        if lst: gexc[str(A)] = lst
    block_sets = {str(A): gexc.get(str(A), []) for A in range(BLOCK_LO, BLOCK_HI + 1)}
    assert block_sets == rows["block_sets"]
    assert gexc == rows["global_sets"]
    block_cells = sum(len(v) for v in block_sets.values())
    block_primes = sorted({p for v in block_sets.values() for p in v})
    clean = [p for p in PRIMES if p not in set(block_primes)]
    global_primes = sorted({p for v in gexc.values() for p in v})
    assert block_cells == 125 and len(block_primes) == 97 and len(clean) == 160 and len(global_primes) == 199
    assert block_primes == rows["block_exception_primes"] and clean == rows["clean_primes"]
    assert global_primes == rows["global_exception_primes"]
    pred_match = all(block_sets[str(A)] == PRED_BLOCK_SETS[A] for A in range(BLOCK_LO, BLOCK_HI + 1))
    assert pred_match
    # --- pre-registered counts and d>1 list ---
    cells = rows["cells"]
    assert len(cells) == 125
    expected_pairs = {(A, p) for A in range(BLOCK_LO, BLOCK_HI + 1) for p in block_sets[str(A)]}
    assert {(c["A"], c["p"]) for c in cells} == expected_pairs
    max_d_obs = 0; dgt1 = []; moduli_checked = 0
    for c in cells:
        d = verify_cell(c)
        if d > 1:
            dgt1.append([c["A"], c["p"], d]); moduli_checked += 1
        if d > max_d_obs: max_d_obs = d
    dgt1_sorted = sorted(dgt1)
    assert dgt1_sorted == sorted(rows["d_gt1_cells"]) == sorted(PRED_DGT1)
    assert len(dgt1) == 76 and max_d_obs == 6
    assert sorted([c for c in dgt1 if c[2] == 6]) == [[161, 691, 6], [161, 829, 6], [168, 241, 6], [175, 1601, 6], [180, 331, 6]]
    assert sorted([c for c in dgt1 if c[2] == 5]) == [[175, 211, 5], [175, 281, 5], [175, 631, 5], [175, 911, 5], [176, 257, 5]]
    # --- split-witness tables recomputed ---
    orders_by_p = {}
    for A in range(2, GLOBAL_HI + 1):
        for p in gexc.get(str(A), []): orders_by_p.setdefault(p, []).append(A)
    local_by_p = {}
    for A in range(BLOCK_LO, BLOCK_HI + 1):
        for p in block_sets[str(A)]: local_by_p.setdefault(p, []).append(A)
    def make_tbl(byp, primes):
        out = {}
        for p in primes:
            orders = sorted(byp.get(p, []))
            ords = {str(A): ord_mod(p, A) for A in orders}
            split = [A for A in orders if (p - 1) % A == 0]
            out[str(p)] = {"orders": orders, "ords": ords, "split_orders": split, "holds": len(split) > 0}
        return out
    local_tbl = make_tbl(local_by_p, block_primes)
    global_block_tbl = make_tbl(orders_by_p, block_primes)
    global_all_tbl = make_tbl(orders_by_p, global_primes)
    sp = rows["split"]
    assert local_tbl == sp["local"] and global_block_tbl == sp["global_block_primes"] and global_all_tbl == sp["global_all"]
    local_fail = [p for p in block_primes if not local_tbl[str(p)]["holds"]]
    gfail_block = [p for p in block_primes if not global_block_tbl[str(p)]["holds"]]
    gfail_all = [p for p in global_primes if not global_all_tbl[str(p)]["holds"]]
    resolved_below_161 = [p for p in block_primes if (not local_tbl[str(p)]["holds"]) and global_block_tbl[str(p)]["holds"]]
    assert local_fail == sp["local_failures"] and gfail_block == sp["global_failures_block_primes"] and gfail_all == sp["global_failures_all"]
    assert resolved_below_161 == sp["resolved_below_161"]
    assert local_fail == [211, 229, 233, 239, 241, 251, 257, 263, 271, 281, 307, 379, 397, 409, 421, 431, 433, 449, 457, 463, 547, 571, 593, 601, 613, 617, 631, 683, 691, 739, 757, 769, 827, 829, 911, 919, 953, 1013, 1093, 1103, 1171, 1231, 1279, 1427, 1429, 1453, 1559, 1601, 1723]
    assert resolved_below_161 == [p for p in local_fail if p != 1427]
    assert gfail_block == [1427] and gfail_all == [1087, 1181, 1427]
    assert global_all_tbl["1087"] == {"orders": [128], "ords": {"128": 2}, "split_orders": [], "holds": False}
    assert global_all_tbl["1181"] == {"orders": [120], "ords": {"120": 2}, "split_orders": [], "holds": False}
    assert global_all_tbl["1427"] == {"orders": [168], "ords": {"168": 2}, "split_orders": [], "holds": False}
    # --- pair statistics computed from verified cells ---
    close2_total = sum(len(c["close2"]) for c in cells)
    univ_total = sum(len(c["universal"]) for c in cells)
    c3_total = sum(len(c["close3"]) for c in cells)
    extra_total = sum(len(c["extra"]) for c in cells)
    univ_cells = sum(1 for c in cells if c["universal"])
    extra_hist = {}
    for c in cells: extra_hist[str(len(c["extra"]))] = extra_hist.get(str(len(c["extra"])), 0) + 1
    dhist = {}
    for c in cells: dhist[str(c["d"])] = dhist.get(str(c["d"]), 0) + 1
    assert close2_total == 91 and univ_cells == 68 and univ_total == 136 and c3_total == 2398 and extra_total == 2262
    summary = {
        "ok": True, "task": "T-2237",
        "block": {"orders": 20, "cells": block_cells, "exception_primes": len(block_primes),
                  "clean_primes": len(clean), "predictions_matched": pred_match,
                  "d_hist": dict(sorted(dhist.items(), key=lambda kv: int(kv[0]))),
                  "d_gt1_cells": 76, "d_gt1_prediction_matched": True,
                  "max_d": 6, "max_d_cells": [[161, 691], [161, 829], [168, 241], [175, 1601], [180, 331]],
                  "d5_cells": [[175, 211], [175, 281], [175, 631], [175, 911], [176, 257]]},
        "fields": {"cells_certified": 125, "split_Fp_cells": 49, "extension_cells": 76,
                   "rabin_moduli_verified": moduli_checked, "exact_order_roots": 125,
                   "mu_closure_inverses": 125, "neg1_iff_even": 125, "frobenius_closed_extra": 125},
        "pairs": {"close2_total": close2_total, "close2_matches_parity": 125,
                  "universal_cells": univ_cells, "universal_pairs": univ_total,
                  "close3_total": c3_total, "extra_total": extra_total,
                  "extra_per_cell_hist": dict(sorted(extra_hist.items(), key=lambda kv: int(kv[0]))),
                  "every_exception_cell_has_extra": True},
        "split_witness": {"local_holds": len(block_primes) - len(local_fail), "local_of": len(block_primes),
                          "local_failures_count": len(local_fail), "local_failures": local_fail,
                          "resolved_only_below_161": resolved_below_161,
                          "block_primes_global_holds": len(block_primes) - len(gfail_block),
                          "block_global_failures": gfail_block,
                          "global_exception_primes": len(global_primes),
                          "global_holds": len(global_primes) - len(gfail_all),
                          "global_failures_all": gfail_all,
                          "counterexamples": {"1087": {"orders": [128], "ords": {"128": 2}, "split_orders": []},
                                              "1181": {"orders": [120], "ords": {"120": 2}, "split_orders": []},
                                              "1427": {"orders": [168], "ords": {"168": 2}, "split_orders": []}}},
        "verdict": {"block_atlas_confirmed": True, "block_global_split_witness_holds": len(gfail_block) == 0,
                    "global_split_witness_refuted": len(gfail_all) > 0,
                    "outcome": "refutes",
                    "reason": "all 125 block cells, 19 nonempty order sets, 76 d>1 cells, fields and pair census match; block exception prime 1427 has no split order in A<=180 (only order 168,d=2); across all 199 A<=180 exception primes, global failures are 1087 (order 128), 1181 (order 120), 1427 (order 168)",
                    "scope": "uniform independent-unit fold idealisation; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2237.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
