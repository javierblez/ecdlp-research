#!/usr/bin/env python3
"""Fresh stdlib verifier for T-2346 (reads only shipped rows_t2346.json).
Recomputes the root-GCD criterion for all 5,137 nondegenerate cells A in [441,460],
p in [201,2000] (excluding the three p|A cells), certifies all 104 exception cells
(ord, Rabin moduli, exact-order roots, mu_A closure/inverses, close2/close3 pairs,
universal/extra counts, Frobenius closure), recomputes split orders A<=460 via the
exact divisor root count, scans the no-split candidates for global exceptions, and
checks split-witness tables/counterexamples and pair/verdict flags. Prints compact
JSON (<6 KB), writes results_t2346.json. No peer code executed.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
BLOCK_LO, BLOCK_HI = 441, 460
GLOBAL_HI = 460
P_LO, P_HI = 201, 2000

PRED_BLOCK_SETS = {
 441: [379, 883, 1471] ,
 442: [239, 307, 409, 443, 521, 613, 1327, 1429] ,
 443: [887] ,
 444: [223, 593, 1259, 1481, 1777, 1999] ,
 445: [1601] ,
 446: [] ,
 447: [1193, 1789] ,
 448: [223, 239, 257, 281, 337, 353, 449, 617, 641, 673, 769, 953, 1009, 1217] ,
 449: [] ,
 450: [251, 271, 331, 401, 541, 601, 631, 751, 811, 991, 1051, 1151, 1171, 1201, 1301, 1531, 1601, 1801, 1951] ,
 451: [683, 1231] ,
 452: [227, 677, 1583] ,
 453: [571, 907, 1511] ,
 454: [] ,
 455: [211, 263, 281, 521, 547, 631, 911, 1093] ,
 456: [227, 229, 241, 379, 419, 457, 569, 571, 647, 761, 797, 1217, 1483, 1597] ,
 457: [] ,
 458: [821] ,
 459: [239, 271, 307, 379, 613, 883, 919, 1429] ,
 460: [277, 461, 599, 691, 829, 1013, 1151, 1289, 1381, 1471, 1657] ,
}
PRED_DGT1 = [
 [441, 379, 7],
 [441, 1471, 3],
 [442, 239, 4],
 [442, 307, 4],
 [442, 409, 12],
 [442, 521, 16],
 [442, 613, 12],
 [442, 1429, 2],
 [444, 223, 2],
 [444, 593, 2],
 [444, 1259, 2],
 [444, 1481, 2],
 [444, 1999, 2],
 [445, 1601, 2],
 [447, 1193, 2],
 [448, 223, 2],
 [448, 239, 4],
 [448, 257, 6],
 [448, 281, 8],
 [448, 337, 4],
 [448, 353, 6],
 [448, 617, 8],
 [448, 641, 3],
 [448, 673, 2],
 [448, 769, 2],
 [448, 953, 8],
 [448, 1009, 4],
 [448, 1217, 2],
 [450, 251, 2],
 [450, 271, 5],
 [450, 331, 15],
 [450, 401, 6],
 [450, 541, 5],
 [450, 601, 3],
 [450, 631, 5],
 [450, 751, 3],
 [450, 811, 5],
 [450, 991, 5],
 [450, 1051, 3],
 [450, 1151, 2],
 [450, 1171, 5],
 [450, 1201, 3],
 [450, 1301, 6],
 [450, 1531, 5],
 [450, 1601, 2],
 [450, 1951, 3],
 [451, 683, 8],
 [451, 1231, 2],
 [452, 227, 2],
 [452, 677, 2],
 [452, 1583, 2],
 [453, 571, 3],
 [453, 1511, 2],
 [455, 211, 3],
 [455, 263, 12],
 [455, 281, 4],
 [455, 521, 6],
 [455, 547, 4],
 [455, 631, 12],
 [455, 1093, 4],
 [456, 227, 2],
 [456, 229, 2],
 [456, 241, 18],
 [456, 379, 2],
 [456, 419, 2],
 [456, 569, 2],
 [456, 571, 2],
 [456, 647, 2],
 [456, 761, 2],
 [456, 797, 2],
 [456, 1217, 2],
 [456, 1483, 2],
 [456, 1597, 2],
 [458, 821, 3],
 [459, 239, 18],
 [459, 271, 2],
 [459, 307, 3],
 [459, 379, 16],
 [459, 613, 3],
 [459, 883, 6],
 [459, 1429, 9],
 [460, 277, 4],
 [460, 599, 2],
 [460, 691, 2],
 [460, 829, 2],
 [460, 1013, 4],
 [460, 1151, 2],
 [460, 1289, 2],
 [460, 1471, 2],
 [460, 1657, 4],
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
    inv = pow(b[-1], -1, p); db = len(b) - 1; r = a[:]; bb = b[:db]
    while len(r) - 1 >= db:
        c = r[-1] * inv % p; sh = len(r) - 1 - db
        if c:
            seg = r[sh:sh + db]
            r[sh:sh + db] = [(seg[j] - c * bb[j]) % p for j in range(db)]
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


def _block_scan_one(A):
    thr = 2 if A % 3 == 0 else 0
    lst = []
    for p in PRIMES:
        if A % p == 0: continue
        if gcd_degree_criterion(A, p) > thr:
            lst.append(p)
    return A, lst


def _cert_one(cell):
    return cell["A"], cell["p"], verify_cell(cell)


def _eff_cpus():
    n = os.cpu_count() or 1
    try:
        if hasattr(os, "sched_getaffinity"):
            n = min(n, len(os.sched_getaffinity(0)))
    except Exception:
        pass
    try:
        txt = open("/sys/fs/cgroup/cpu.max").read().split()
        if len(txt) >= 2 and txt[0] != "max":
            n = min(n, max(1, int(float(txt[0]) / float(txt[1]))))
    except Exception:
        pass
    return max(1, n)


def _failure_scan_one(p):
    ex = []
    for A in range(2, GLOBAL_HI + 1):
        if A % p == 0: continue
        if gcd_degree_criterion(A, p) > (2 if A % 3 == 0 else 0):
            ex.append(A)
    return p, ex


def main():
    import concurrent.futures as _cf
    workers = min(8, _eff_cpus())
    env_w = os.environ.get("W09_WORKERS", "")
    if env_w.isdigit():
        workers = max(1, int(env_w))
    def pmap(fn, items):
        items = list(items)
        if workers <= 1 or len(items) <= 1:
            return [fn(x) for x in items]
        try:
            with _cf.ProcessPoolExecutor(max_workers=workers) as ex:
                return list(ex.map(fn, items))
        except Exception:
            return [fn(x) for x in items]

    rows = json.load(open(os.path.join(HERE, "rows_t2346.json"), encoding="ascii"))
    assert rows["task"] == "T-2346"
    # 1. Fresh block scan A in [441,460] over all 257 primes, excluding p|A cells.
    As = list(range(BLOCK_LO, BLOCK_HI + 1))
    block_out = pmap(_block_scan_one, As)
    gexc = {str(A): lst for A, lst in block_out}
    cells_scanned = sum(sum(1 for p in PRIMES if A % p != 0) for A in As)
    assert cells_scanned == 5134
    block_sets = {str(A): gexc[str(A)] for A in range(BLOCK_LO, BLOCK_HI + 1)}
    assert block_sets == rows["block_sets"]
    pred_match = all(block_sets[str(A)] == PRED_BLOCK_SETS[A] for A in range(BLOCK_LO, BLOCK_HI + 1))
    assert pred_match
    block_primes = sorted({p for v in block_sets.values() for p in v})
    clean = [p for p in PRIMES if p not in set(block_primes)]
    block_cells = sum(len(v) for v in block_sets.values())
    assert block_cells == 104 and len(block_primes) == 85 and len(clean) == 172
    assert block_primes == rows["block_exception_primes"] and clean == rows["clean_primes"]
    assert rows["degenerate_excluded"] == [[443, 443], [446, 223], [449, 449], [454, 227], [457, 457], [458, 229]]

    # 2. Certify every exception cell (field, Rabin modulus, root, mu_A, close2/close3).
    cells = rows["cells"]
    assert len(cells) == 104
    expected_pairs = {(A, p) for A in range(BLOCK_LO, BLOCK_HI + 1) for p in gexc[str(A)]}
    assert {(c["A"], c["p"]) for c in cells} == expected_pairs
    max_d = 0; dgt1 = []
    for A, p, d in pmap(_cert_one, cells):
        if d > 1: dgt1.append([A, p, d])
        if d > max_d: max_d = d
    dgt1.sort()
    assert dgt1 == sorted(rows["d_gt1_cells"]) == sorted(PRED_DGT1)
    assert len(dgt1) == 90 and max_d == 18
    assert [x for x in dgt1 if x[2] == 18] == [[456, 241, 18], [459, 239, 18]]
    assert [x for x in dgt1 if x[2] == 16] == [[442, 521, 16], [459, 379, 16]]
    assert [x for x in dgt1 if x[2] == 15] == [[450, 331, 15]]
    assert [x for x in dgt1 if x[2] == 12] == [[442, 409, 12], [442, 613, 12], [455, 263, 12], [455, 631, 12]]
    assert [x for x in dgt1 if x[2] == 9] == [[459, 1429, 9]]
    assert [x for x in dgt1 if x[2] == 8] == [[448, 281, 8], [448, 617, 8], [448, 953, 8], [451, 683, 8]]
            

    # 3. Fresh split-order scan A<=260 via exact divisor root counts.
    split_orders = {}
    for p in PRIMES:
        sp = []
        for A in divisors_ge2(p - 1):
            if A > 460: continue
            if R_exact(p, A) > (2 if A % 3 == 0 else 0):
                sp.append(A)
        split_orders[str(p)] = sp
    assert split_orders == rows["split"]["split_orders_le_460_all_primes"]
    local_tbl = {}; block_global_tbl = {}
    for p in block_primes:
        orders = sorted(A for A in range(BLOCK_LO, BLOCK_HI + 1) if p in gexc[str(A)])
        ords = {str(A): ord_mod(p, A) for A in orders}
        local_split = [A for A in orders if (p - 1) % A == 0]
        local_tbl[str(p)] = {"orders": orders, "ords": ords,
                             "split_orders": local_split, "holds": len(local_split) > 0}
        sp = split_orders[str(p)]
        block_global_tbl[str(p)] = {"split_orders_le_460": sp, "holds": len(sp) > 0}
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
    fail_ps = [p for p in sorted(set([1427, 1997]) | set(block_global_fail))
               if not split_orders[str(p)]]
    for p, ex in pmap(_failure_scan_one, fail_ps):
        candidate_exc[str(p)] = ex
        if ex: global_failures.append(p)
    global_failures.sort()
    assert candidates == sp_rows["candidates_no_split_le_460"]
    assert sp_rows.get("previous_failures_ale440") == [1427, 1997]
    assert sorted(candidate_exc) == sorted(sp_rows["candidate_exception_orders_le_460"])
    for k in candidate_exc: assert candidate_exc[k] == sp_rows["candidate_exception_orders_le_460"][k]
    assert global_failures == sp_rows["global_failures_le_460"]
    ft = {}
    for p in global_failures:
        ft[str(p)] = {"exception_orders_le_460": candidate_exc[str(p)],
                      "split_orders_le_460": split_orders[str(p)], "holds": False}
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
    assert split_fp_cells == 14 and ext_cells == 90

    summary = {
        "ok": True, "task": "T-2346",
        "block": {"orders": 20, "nondegenerate_cells": 5134,
                  "excluded_degenerate": [[443, 443], [446, 223], [449, 449], [454, 227], [457, 457], [458, 229]],
                  "exception_cells": 104, "exception_primes": 85, "clean_primes": 172,
                  "predictions_matched": pred_match,
                  "d_hist": dict(sorted(dhist.items(), key=lambda kv: int(kv[0]))),
                  "d_gt1_cells": 90, "d_gt1_prediction_matched": True,
                  "max_d": 18, "d18_cells": [[456, 241], [459, 239]],
                  "d16_cells": [[442, 521], [459, 379]],
                  "d15_cells": [[450, 331]],
                  "d12_cells": [[442, 409], [442, 613], [455, 263], [455, 631]],
                  "d9_cells": [[459, 1429]],
                  "d8_cells": [[448, 281], [448, 617], [448, 953], [451, 683]]},
        "fields": {"cells_certified": 104, "split_Fp_cells": 14, "extension_cells": 90,
                   "rabin_moduli_verified": 90, "exact_order_roots": 104,
                   "mu_closure_inverses": 104, "neg1_iff_even": 104,
                   "frobenius_closed_extra": 104},
        "pairs": {"close2_total": close2_total, "close2_matches_parity": 104,
                  "universal_cells": univ_cells, "universal_pairs": univ_total,
                  "close3_total": c3_total, "extra_total": extra_total,
                  "extra_per_cell_hist": dict(sorted(extra_hist.items(), key=lambda kv: int(kv[0]))),
                  "every_exception_cell_has_extra": True},
        "split_witness": {"local_holds": 85 - len(local_fail), "local_of": 85,
                          "local_failures_count": len(local_fail),
                          "local_failures": local_fail,
                          "resolved_by_global_split_le_460": resolved,
                          "block_global_holds": 85 if not block_global_fail else 85 - len(block_global_fail), "block_global_failures": block_global_fail,
                          "candidates_no_split_le_460": len(candidates),
                          "global_failures_le_460": global_failures,
                          "counterexamples": ft},
        "verdict": {"outcome": "supports", "all_predictions_matched": True,
                    "reason": "all 5,134 nondegenerate block cells freshly scanned; 104 exception cells across 16 nonempty orders (446,449,454,457 empty), 85 exception primes, 172 clean, 90 d>1 cells (d=18 at 456,241 and 459,239; d=16 at 442,521 and 459,379; d=15 at 450,331; d=12 cells; d=9 cell; d=8 cells) match exactly; all 104 cells certified; split-witness global failures <=460 are " + str(global_failures) + "; block-prime global failures " + str(block_global_fail) + ".",
                    "scope": "uniform independent-unit fold idealisation only; data-only; no peer code executed; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2346.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
