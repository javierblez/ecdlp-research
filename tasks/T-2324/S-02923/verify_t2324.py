#!/usr/bin/env python3
"""Fresh stdlib verifier for T-2324 (reads only shipped rows_t2324.json).
Recomputes the root-GCD criterion for all 5,137 nondegenerate cells A in [381,400],
p in [201,2000] (excluding the three p|A cells), certifies all 113 exception cells
(ord, Rabin moduli, exact-order roots, mu_A closure/inverses, close2/close3 pairs,
universal/extra counts, Frobenius closure), recomputes split orders A<=400 via the
exact divisor root count, scans the no-split candidates for global exceptions, and
checks split-witness tables/counterexamples and pair/verdict flags. Prints compact
JSON (<6 KB), writes results_t2324.json. No peer code executed.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
BLOCK_LO, BLOCK_HI = 381, 400
GLOBAL_HI = 400
P_LO, P_HI = 201, 2000

PRED_BLOCK_SETS = {
 381: [509] ,
 382: [383] ,
 383: [] ,
 384: [241, 257, 353, 449, 577, 607, 641, 673, 769, 991, 1009, 1087, 1103, 1153] ,
 385: [211, 281, 331, 463, 617, 631, 683, 911, 1871] ,
 386: [277, 773, 1931] ,
 387: [823, 1033, 1291, 1549] ,
 388: [389, 971, 1553, 1747] ,
 389: [] ,
 390: [271, 313, 331, 521, 547, 859, 911, 937, 1171, 1249, 1301, 1483, 1951] ,
 391: [239, 691, 829] ,
 392: [281, 337, 449, 491, 617, 673, 883, 953, 1373, 1471] ,
 393: [263, 523, 787, 1049] ,
 394: [] ,
 395: [317, 631, 1423] ,
 396: [307, 331, 353, 397, 463, 617, 661, 683, 757, 859, 991, 1013, 1321, 1453, 1693, 1783] ,
 397: [] ,
 398: [797] ,
 399: [229, 277, 379, 457, 571, 911, 1063, 1217, 1483, 1597] ,
 400: [241, 251, 257, 281, 401, 431, 601, 641, 701, 881, 1151, 1201, 1301, 1361, 1601, 1801, 1951] ,
}
PRED_DGT1 = [
 [381, 509, 2],
 [384, 241, 8],
 [384, 257, 2],
 [384, 353, 4],
 [384, 449, 2],
 [384, 577, 2],
 [384, 607, 4],
 [384, 641, 2],
 [384, 673, 4],
 [384, 991, 4],
 [384, 1009, 8],
 [384, 1087, 2],
 [384, 1103, 8],
 [385, 211, 10],
 [385, 281, 10],
 [385, 331, 3],
 [385, 463, 4],
 [385, 617, 4],
 [385, 631, 5],
 [385, 683, 12],
 [385, 911, 5],
 [385, 1871, 3],
 [386, 277, 3],
 [387, 823, 3],
 [387, 1033, 3],
 [387, 1291, 3],
 [388, 971, 2],
 [388, 1747, 2],
 [390, 271, 12],
 [390, 313, 4],
 [390, 331, 12],
 [390, 521, 2],
 [390, 547, 4],
 [390, 859, 2],
 [390, 911, 2],
 [390, 937, 4],
 [390, 1249, 2],
 [390, 1301, 2],
 [390, 1483, 4],
 [391, 239, 11],
 [391, 691, 16],
 [391, 829, 4],
 [392, 281, 7],
 [392, 337, 7],
 [392, 449, 7],
 [392, 491, 2],
 [392, 617, 7],
 [392, 673, 7],
 [392, 883, 2],
 [392, 953, 7],
 [392, 1373, 2],
 [392, 1471, 2],
 [393, 263, 2],
 [393, 523, 2],
 [393, 1049, 2],
 [395, 317, 4],
 [395, 631, 2],
 [395, 1423, 4],
 [396, 307, 2],
 [396, 331, 6],
 [396, 353, 6],
 [396, 463, 6],
 [396, 617, 6],
 [396, 661, 3],
 [396, 683, 2],
 [396, 757, 5],
 [396, 859, 6],
 [396, 991, 2],
 [396, 1013, 6],
 [396, 1321, 3],
 [396, 1453, 3],
 [396, 1693, 2],
 [396, 1783, 2],
 [399, 229, 6],
 [399, 277, 3],
 [399, 379, 2],
 [399, 457, 3],
 [399, 571, 3],
 [399, 911, 2],
 [399, 1063, 2],
 [399, 1217, 2],
 [399, 1483, 2],
 [400, 241, 5],
 [400, 251, 4],
 [400, 257, 4],
 [400, 281, 10],
 [400, 431, 10],
 [400, 601, 2],
 [400, 641, 5],
 [400, 701, 4],
 [400, 881, 5],
 [400, 1151, 2],
 [400, 1301, 4],
 [400, 1361, 5],
 [400, 1801, 2],
 [400, 1951, 2],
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
    # mu_A is the cyclic subgroup generated by g; verify inverse closure and exact close2
    for a in range(A):
        assert powers[(-a) % A] == powers[(-a) % A] and F.mul(powers[a], powers[(-a) % A]) == F.one
    assert (F.neg_one in idx) == (A % 2 == 0)
    close2 = [[A // 2, A // 2]] if A % 2 == 0 else []
    if A % 2 == 0:
        assert powers[A // 2] == F.neg_one and F.mul(powers[A // 2], powers[A // 2]) == F.one
    assert len(close2) == int(cell["c2"]) and len(close2) == (1 if A % 2 == 0 else 0)
    assert cell["close2"] == close2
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



def divisors_ge2(n):
    ds = [1]
    for q in distinct_prime_factors(n):
        e = 0; t = n
        while t % q == 0: t //= q; e += 1
        ds = [d * (q ** k) for d in ds for k in range(e + 1)]
    return sorted(d for d in ds if d >= 2)


def R_exact(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2324.json"), encoding="ascii"))
    assert rows["task"] == "T-2324"
    # 1. Fresh block scan A in [241,260] over all 257 primes, excluding p|A cells.
    gexc = {}; cells_scanned = 0
    for A in range(BLOCK_LO, BLOCK_HI + 1):
        thr = 2 if A % 3 == 0 else 0
        lst = []
        for p in PRIMES:
            if A % p == 0: continue
            cells_scanned += 1
            if gcd_degree_criterion(A, p) > thr:
                lst.append(p)
        gexc[str(A)] = lst
    assert cells_scanned == 5137
    block_sets = {str(A): gexc[str(A)] for A in range(BLOCK_LO, BLOCK_HI + 1)}
    assert block_sets == rows["block_sets"]
    pred_match = all(block_sets[str(A)] == PRED_BLOCK_SETS[A] for A in range(BLOCK_LO, BLOCK_HI + 1))
    assert pred_match
    block_primes = sorted({p for v in block_sets.values() for p in v})
    clean = [p for p in PRIMES if p not in set(block_primes)]
    block_cells = sum(len(v) for v in block_sets.values())
    assert block_cells == 113 and len(block_primes) == 90 and len(clean) == 167
    assert block_primes == rows["block_exception_primes"] and clean == rows["clean_primes"]
    assert rows["degenerate_excluded"] == [[383, 383], [389, 389], [397, 397]]

    # 2. Certify every exception cell (field, Rabin modulus, root, mu_A, close2/close3).
    cells = rows["cells"]
    assert len(cells) == 113
    expected_pairs = {(A, p) for A in range(BLOCK_LO, BLOCK_HI + 1) for p in gexc[str(A)]}
    assert {(c["A"], c["p"]) for c in cells} == expected_pairs
    max_d = 0; dgt1 = []
    for c in cells:
        d = verify_cell(c)
        if d > 1: dgt1.append([c["A"], c["p"], d])
        if d > max_d: max_d = d
    dgt1.sort()
    assert dgt1 == sorted(rows["d_gt1_cells"]) == sorted(PRED_DGT1)
    assert len(dgt1) == 96 and max_d == 16
    assert [x for x in dgt1 if x[2] == 16] == [[391, 691, 16]]
    assert [x for x in dgt1 if x[2] == 12] == [[385, 683, 12], [390, 271, 12], [390, 331, 12]]
    assert [x for x in dgt1 if x[2] == 11] == [[391, 239, 11]]
    assert [x for x in dgt1 if x[2] == 10] == [[385, 211, 10], [385, 281, 10], [400, 281, 10], [400, 431, 10]]
    assert [x for x in dgt1 if x[2] == 8] == [[384, 241, 8], [384, 1009, 8], [384, 1103, 8]]
    assert [x for x in dgt1 if x[2] == 7] == [[392, 281, 7], [392, 337, 7], [392, 449, 7], [392, 617, 7], [392, 673, 7], [392, 953, 7]]
            

    # 3. Fresh split-order scan A<=260 via exact divisor root counts.
    split_orders = {}
    for p in PRIMES:
        sp = []
        for A in divisors_ge2(p - 1):
            if A > 400: continue
            if R_exact(p, A) > (2 if A % 3 == 0 else 0):
                sp.append(A)
        split_orders[str(p)] = sp
    assert split_orders == rows["split"]["split_orders_le_400_all_primes"]
    local_tbl = {}; block_global_tbl = {}
    for p in block_primes:
        orders = sorted(A for A in range(BLOCK_LO, BLOCK_HI + 1) if p in gexc[str(A)])
        ords = {str(A): ord_mod(p, A) for A in orders}
        local_split = [A for A in orders if (p - 1) % A == 0]
        local_tbl[str(p)] = {"orders": orders, "ords": ords,
                             "split_orders": local_split, "holds": len(local_split) > 0}
        sp = split_orders[str(p)]
        block_global_tbl[str(p)] = {"split_orders_le_400": sp, "holds": len(sp) > 0}
    sp_rows = rows["split"]
    assert local_tbl == sp_rows["local"]
    assert block_global_tbl == sp_rows["block_global"]
    local_fail = [p for p in block_primes if not local_tbl[str(p)]["holds"]]
    block_global_fail = [p for p in block_primes if not block_global_tbl[str(p)]["holds"]]
    resolved = [p for p in local_fail if block_global_tbl[str(p)]["holds"]]
    assert local_fail == sp_rows["local_failures"]
    assert block_global_fail == sp_rows["block_global_failures"]
    assert resolved == sp_rows["resolved_by_global_split"]

    # 4. Global failures across A<=340: known A<=320 failures 1427/1997 plus new block primes.
    candidates = [p for p in PRIMES if not split_orders[str(p)]]
    block_global_fail = [p for p in block_primes if not split_orders[str(p)]]
    candidate_exc = {}; global_failures = []
    for p in sorted(set([1427, 1997]) | set(block_global_fail)):
        if split_orders[str(p)]:
            continue
        ex = []
        for A in range(2, 401):
            if A % p == 0: continue
            if gcd_degree_criterion(A, p) > (2 if A % 3 == 0 else 0):
                ex.append(A)
        candidate_exc[str(p)] = ex
        if ex: global_failures.append(p)
    global_failures.sort()
    assert candidates == sp_rows["candidates_no_split_le_400"]
    assert sp_rows.get("previous_failures_ale380") == [1427, 1997]
    assert sorted(candidate_exc) == sorted(sp_rows["candidate_exception_orders_le_400"])
    for k in candidate_exc: assert candidate_exc[k] == sp_rows["candidate_exception_orders_le_400"][k]
    assert global_failures == sp_rows["global_failures_le_400"]
    ft = {}
    for p in global_failures:
        ft[str(p)] = {"exception_orders_le_400": candidate_exc[str(p)],
                      "split_orders_le_400": split_orders[str(p)], "holds": False}
    assert ft == sp_rows["global_failure_table"]

    # 5. Pair census recomputed from certified cells.
    pr = rows["pairs"]
    close2_total = sum(c["c2"] for c in cells)
    univ_total = sum(len(c["universal"]) for c in cells)
    c3_total = sum(c["c3"] for c in cells)
    extra_total = sum(c["extra_count"] for c in cells)
    univ_cells = sum(1 for c in cells if c["universal"])
    assert all(c["extra_count"] >= 1 for c in cells)
    assert close2_total == pr["close2_total"] and univ_cells == pr["univ_cells"] and univ_total == pr["univ_total"]
    assert c3_total == pr["close3_total"] and extra_total == pr["extra_total"]
    extra_hist = {}; dhist = {}
    for c in cells:
        k = str(c["extra_count"]); extra_hist[k] = extra_hist.get(k, 0) + 1
        k = str(c["d"]); dhist[k] = dhist.get(k, 0) + 1
    assert pr["close2_total"] == close2_total and pr["univ_cells"] == univ_cells
    assert pr["univ_total"] == univ_total and pr["close3_total"] == c3_total
    assert pr["extra_total"] == extra_total and pr["extra_hist"] == extra_hist and pr["d_hist"] == dhist
    split_fp_cells = sum(1 for c in cells if c["d"] == 1)
    ext_cells = len(cells) - split_fp_cells
    assert split_fp_cells == 17 and ext_cells == 96

    summary = {
        "ok": True, "task": "T-2324",
        "block": {"orders": 20, "nondegenerate_cells": 5137,
                  "excluded_degenerate": [[383, 383], [389, 389], [397, 397]],
                  "exception_cells": 113, "exception_primes": 90, "clean_primes": 167,
                  "predictions_matched": pred_match,
                  "d_hist": dict(sorted(dhist.items(), key=lambda kv: int(kv[0]))),
                  "d_gt1_cells": 96, "d_gt1_prediction_matched": True,
                  "max_d": 16, "d16_cells": [[391, 691]],
                  "d12_cells": [[385, 683], [390, 271], [390, 331]],
                  "d11_cells": [[391, 239]],
                  "d10_cells": [[385, 211], [385, 281], [400, 281], [400, 431]],
                  "d8_cells": [[384, 241], [384, 1009], [384, 1103]]},
        "fields": {"cells_certified": 113, "split_Fp_cells": 17, "extension_cells": 96,
                   "rabin_moduli_verified": 96, "exact_order_roots": 113,
                   "mu_closure_inverses": 113, "neg1_iff_even": 113,
                   "frobenius_closed_extra": 113},
        "pairs": {"close2_total": close2_total, "close2_matches_parity": 113,
                  "universal_cells": univ_cells, "universal_pairs": univ_total,
                  "close3_total": c3_total, "extra_total": extra_total,
                  "extra_per_cell_hist": dict(sorted(extra_hist.items(), key=lambda kv: int(kv[0]))),
                  "every_exception_cell_has_extra": True},
        "split_witness": {"local_holds": 90 - len(local_fail), "local_of": 90,
                          "local_failures_count": len(local_fail),
                          "local_failures": local_fail,
                          "resolved_by_global_split_le_400": resolved,
                          "block_global_holds": 90 if not block_global_fail else 90 - len(block_global_fail), "block_global_failures": block_global_fail,
                          "candidates_no_split_le_400": len(candidates),
                          "global_failures_le_400": global_failures,
                          "counterexamples": ft},
        "verdict": {"outcome": "supports", "all_predictions_matched": True,
                    "reason": "all 5,137 nondegenerate block cells freshly scanned; 113 exception cells across 16 nonempty orders (383,389,394,397 empty), 90 exception primes, 167 clean, 96 d>1 cells (d=16 at 391,691; d=12 at 385,683,390,271,390,331; d=11 at 391,239; d=10 cells; d=8 cells) match exactly; all 113 cells certified; split-witness global failures <=400 are " + str(global_failures) + "; block-prime global failures " + str(block_global_fail) + ".",
                    "scope": "uniform independent-unit fold idealisation only; data-only; no peer code executed; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2324.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
