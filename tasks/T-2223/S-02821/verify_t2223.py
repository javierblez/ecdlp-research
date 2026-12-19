#!/usr/bin/env python3
"""Fresh stdlib verifier for T-2223 (reads only shipped rows_t2223.json).
Recomputes the root-GCD criterion for all A in [2,160] x 257 primes in [201,2000],
checks pre-registered block predictions for A in [141,160], certifies all 103
exception cells (ord, Rabin moduli, exact-order roots, mu_A closure/inverses,
close2/close3 pairs, universal/extra counts, Frobenius closure), recomputes
local/global split-witness tables and counterexamples, and prints/writes compact
results JSON (<6 KB). No peer code executed; uniform independent-unit
idealisation only.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
BLOCK_LO, BLOCK_HI = 141, 160
GLOBAL_HI = 160
P_LO, P_HI = 201, 2000

PRED_BLOCK_SETS = {
 141: [283, 751, 1129, 1693, 1787],
 142: [569, 853, 1279, 1847],
 143: [683, 859],
 144: [241, 257, 433, 577, 673, 757, 937, 1009, 1153, 1297, 1873],
 145: [1451],
 146: [283, 293, 439, 877, 1607, 1753],
 147: [883, 1471],
 148: [223, 593, 1259, 1481, 1777, 1999],
 149: [1193, 1789],
 150: [251, 271, 331, 401, 601, 751, 1051, 1151, 1201, 1301, 1601, 1801, 1951],
 151: [907, 1511],
 152: [229, 419, 457, 647, 761, 1217, 1483],
 153: [239, 307, 613, 883, 919, 1429],
 154: [463, 617, 683],
 155: [311, 373, 1861],
 156: [233, 313, 521, 547, 677, 859, 937, 1093, 1171, 1249, 1301, 1483, 1613, 1873],
 157: [1571],
 158: [317, 1423],
 159: [1697],
 160: [241, 257, 281, 353, 401, 431, 449, 641, 881, 1201, 1361, 1601],
}
PRED_DGT1 = [
 [141, 751, 2], [141, 1787, 2], [143, 683, 12], [144, 241, 3], [144, 257, 6],
 [144, 673, 3], [144, 757, 4], [144, 937, 2], [146, 283, 3], [148, 223, 2],
 [148, 1259, 2], [148, 1999, 2], [150, 251, 2], [150, 271, 5], [150, 331, 5],
 [150, 401, 2], [150, 1151, 2], [150, 1301, 2], [150, 1601, 2], [152, 229, 2],
 [152, 419, 2], [152, 647, 2], [152, 1483, 2], [153, 239, 6], [153, 883, 2],
 [153, 1429, 3], [154, 683, 3], [155, 373, 4], [156, 233, 2], [156, 521, 2],
 [156, 547, 2], [156, 677, 2], [156, 859, 2], [156, 1171, 2], [156, 1301, 2],
 [156, 1483, 2], [156, 1613, 2], [159, 1697, 2], [160, 241, 2], [160, 257, 4],
 [160, 281, 4], [160, 353, 4], [160, 401, 2], [160, 431, 2], [160, 449, 2],
 [160, 881, 2], [160, 1201, 2], [160, 1361, 2],
]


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


def gcd_degree_criterion(A, p):
    a = [p - 1] + [0] * (A - 1) + [1]
    b = [math.comb(A, k) % p for k in range(A + 1)]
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
    rows = json.load(open(os.path.join(HERE, "rows_t2223.json"), encoding="ascii"))
    assert rows["task"] == "T-2223"
    # --- fresh criterion scan global A=2..160 ---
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
    assert block_cells == 103 and len(block_primes) == 89 and len(clean) == 168 and len(global_primes) == 188
    assert block_primes == rows["block_exception_primes"] and clean == rows["clean_primes"]
    assert global_primes == rows["global_exception_primes"]
    pred_match = all(block_sets[str(A)] == PRED_BLOCK_SETS[A] for A in range(BLOCK_LO, BLOCK_HI + 1))
    assert pred_match
    # --- pre-registered counts and d>1 list ---
    cells = rows["cells"]
    assert len(cells) == 103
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
    assert len(dgt1) == 48 and max_d_obs == 12
    assert [c for c in dgt1 if c[2] == 12] == [[143, 683, 12]]
    assert sorted([c for c in dgt1 if c[2] == 6]) == [[144, 257, 6], [153, 239, 6]]
    assert sorted([c for c in dgt1 if c[2] == 5]) == [[150, 271, 5], [150, 331, 5]]
    assert sorted([c for c in dgt1 if c[2] == 4]) == [[144, 757, 4], [155, 373, 4], [160, 257, 4], [160, 281, 4], [160, 353, 4]]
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
    resolved_below_141 = [p for p in block_primes if (not local_tbl[str(p)]["holds"]) and global_block_tbl[str(p)]["holds"]]
    assert local_fail == sp["local_failures"] and gfail_block == sp["global_failures_block_primes"] and gfail_all == sp["global_failures_all"]
    assert resolved_below_141 == sp["resolved_below_141"]
    assert local_fail == [223, 229, 233, 239, 241, 251, 257, 271, 281, 331, 353, 373, 401, 419, 431, 449, 521, 547, 647, 673, 677, 683, 757, 881, 1151, 1171, 1259, 1301, 1361, 1429, 1483, 1613, 1697, 1787, 1999]
    assert resolved_below_141 == local_fail
    assert gfail_block == [] and gfail_all == [1087, 1181]
    assert global_all_tbl["1087"] == {"orders": [128], "ords": {"128": 2}, "split_orders": [], "holds": False}
    assert global_all_tbl["1181"] == {"orders": [120], "ords": {"120": 2}, "split_orders": [], "holds": False}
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
    assert close2_total == 78 and univ_cells == 52 and univ_total == 104 and c3_total == 1973 and extra_total == 1869
    summary = {
        "ok": True, "task": "T-2223",
        "block": {"orders": 20, "cells": block_cells, "exception_primes": len(block_primes),
                  "clean_primes": len(clean), "predictions_matched": pred_match,
                  "d_hist": dict(sorted(dhist.items(), key=lambda kv: int(kv[0]))),
                  "d_gt1_cells": 48, "d_gt1_prediction_matched": True,
                  "max_d": 12, "max_d_cell": [143, 683],
                  "d6_cells": [[144, 257], [153, 239]],
                  "d5_cells": [[150, 271], [150, 331]],
                  "d4_cells": [[144, 757], [155, 373], [160, 257], [160, 281], [160, 353]]},
        "fields": {"cells_certified": 103, "split_Fp_cells": 55, "extension_cells": 48,
                   "rabin_moduli_verified": moduli_checked, "exact_order_roots": 103,
                   "mu_closure_inverses": 103, "neg1_iff_even": 103, "frobenius_closed_extra": 103},
        "pairs": {"close2_total": close2_total, "close2_matches_parity": 103,
                  "universal_cells": univ_cells, "universal_pairs": univ_total,
                  "close3_total": c3_total, "extra_total": extra_total,
                  "extra_per_cell_hist": dict(sorted(extra_hist.items(), key=lambda kv: int(kv[0]))),
                  "every_exception_cell_has_extra": True},
        "split_witness": {"local_holds": len(block_primes) - len(local_fail), "local_of": len(block_primes),
                          "local_failures_count": len(local_fail), "local_failures": local_fail,
                          "resolved_only_below_141": resolved_below_141,
                          "block_primes_global_holds": len(block_primes) - len(gfail_block),
                          "block_global_failures": gfail_block,
                          "global_exception_primes": len(global_primes),
                          "global_holds": len(global_primes) - len(gfail_all),
                          "global_failures_all": gfail_all,
                          "counterexamples": {"1087": {"orders": [128], "ords": {"128": 2}, "split_orders": []},
                                              "1181": {"orders": [120], "ords": {"120": 2}, "split_orders": []}}},
        "verdict": {"block_atlas_confirmed": True, "block_global_split_witness_holds": len(gfail_block) == 0,
                    "global_split_witness_refuted": len(gfail_all) > 0,
                    "outcome": "refutes",
                    "reason": "all 103 block cells, 20 sets, 48 d>1 cells, fields and pair census match; every block exception prime has a split order in A<=160 (54 local, 35 only below A=141); across all 188 A<=160 exception primes, 1087 (only order 128,d=2) and 1181 (only order 120,d=2) remain global split-witness counterexamples",
                    "scope": "uniform independent-unit fold idealisation; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2223.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
