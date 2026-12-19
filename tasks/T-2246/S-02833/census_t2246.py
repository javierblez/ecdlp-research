#!/usr/bin/env python3
"""Fresh deterministic stdlib producer for T-2246 (data-only; no peer code).
Part A: split-order S(p) for all 257 primes p in [201,2000], upward pairs,
cross-threshold pairs, 559 endpoint R values and minimal-gap/five-element details.
Part B: scan A in [121,160] for 91 A<=120 clean controls and clean(A<=160) S/M census.
Writes rows_t2246.json."""
import collections, json, math, os, time

HERE = os.path.dirname(os.path.abspath(__file__))
CLEAN91 = [347, 359, 383, 443, 467, 479, 503, 509, 557, 563, 587, 653, 719, 727, 733, 773, 787, 797, 823, 839, 863, 877, 887, 907, 947, 977, 983, 1019, 1039, 1049, 1069, 1087, 1097, 1109, 1123, 1187, 1193, 1217, 1229, 1279, 1283, 1291, 1303, 1307, 1319, 1327, 1367, 1399, 1409, 1427, 1433, 1439, 1447, 1451, 1459, 1487, 1493, 1499, 1511, 1523, 1543, 1571, 1579, 1619, 1621, 1627, 1637, 1663, 1669, 1699, 1709, 1733, 1747, 1759, 1783, 1789, 1811, 1823, 1847, 1867, 1877, 1879, 1901, 1907, 1913, 1931, 1949, 1979, 1987, 1993, 1997]


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


PRIMES = [p for p in range(201, 2001) if is_prime(p)]
assert len(PRIMES) == 257 and len(CLEAN91) == 91


def distinct_prime_factors(n):
    out = []; d = 2; t = n
    while d * d <= t:
        if t % d == 0:
            out.append(d)
            while t % d == 0: t //= d
        d += 1
    if t > 1: out.append(t)
    return out


def divisors_ge2(n): return [d for d in range(2, n + 1) if n % d == 0]


def primitive_root(p):
    fac = distinct_prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac): return g
    raise RuntimeError


def inv_table(p):
    inv = [0] * p; inv[1] = 1
    for x in range(2, p): inv[x] = (p - (p // x) * inv[p % x] % p) % p
    return inv


def split_exc(A, p, g0, inv):
    g = pow(g0, (p - 1) // A, p); pw = [1] * A
    for i in range(1, A): pw[i] = pw[i - 1] * g % p
    idx = set(pw); cnt = 0; thr = 2 if A % 3 == 0 else 0; neg = p - 1
    for u in pw:
        if u == neg: continue
        u2 = (-inv[(u + 1) % p]) % p
        if u2 in idx:
            cnt += 1
            if cnt > thr: return True
    return False


def ord_mod(p, A):
    x = p % A; d = 1
    while x != 1:
        x = x * p % A; d += 1
    return d


def antichain(S):
    M = []
    for A in sorted(S):
        if not any(A % m == 0 for m in M): M.append(A)
    return M


# polynomial gcd degree for general A,p (used for A121..160 clean-control scan)
def pt(a):
    while a and a[-1] == 0: a.pop()
    return a


def pmod_fast(a, b, p):
    inv = pow(b[-1], -1, p); db = len(b) - 1; r = a[:]
    while len(r) - 1 >= db:
        c = r[-1] * inv % p; sh = len(r) - 1 - db
        if c:
            for j in range(db): r[sh + j] = (r[sh + j] - c * b[j]) % p
        r.pop()
        while r and r[-1] == 0: r.pop()
    return r


_BINOM = {}
def gcd_degree_poly(A, p):
    a = [p - 1] + [0] * (A - 1) + [1]
    bc = _BINOM.get(A)
    if bc is None:
        bc = [math.comb(A, k) for k in range(A + 1)]; _BINOM[A] = bc
    b = [c % p for c in bc]
    b[0] = (b[0] - (1 if A % 2 == 0 else -1)) % p
    while b:
        a, b = b, pmod_fast(a, b, p)
    return len(a) - 1


def R_root(A, p, g0):
    """deg gcd(X^A-1,(X+1)^A-(-1)^A) mod p for A|(p-1) via F_p roots."""
    g = pow(g0, (p - 1) // A, p); u = 1
    target = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for _ in range(A):
        if pow((u + 1) % p, A, p) == target: cnt += 1
        u = u * g % p
    return cnt


def main():
    t0 = time.time()
    roots = {}; S_all = {}; M_all = {}
    total_orders = 0
    for p in PRIMES:
        g0 = primitive_root(p); inv = inv_table(p); roots[p] = g0
        sp = []
        for A in divisors_ge2(p - 1):
            if split_exc(A, p, g0, inv): sp.append(A)
        assert sp and sp[-1] == p - 1
        S_all[str(p)] = sp; M_all[str(p)] = antichain(sp); total_orders += len(sp)
    assert total_orders == 1322
    # upward pairs and cross pairs
    total_pairs = cross = both3 = neither3 = 0
    pairs_cross = []
    for p in PRIMES:
        sp = S_all[str(p)]
        for i, A in enumerate(sp):
            for B in sp[i + 1:]:
                if B % A: continue
                total_pairs += 1
                if A % 3 != 0 and B % 3 == 0:
                    cross += 1; pairs_cross.append((p, A, B))
                elif A % 3 == 0: both3 += 1
                else: neither3 += 1
    assert (total_pairs, cross, both3, neither3) == (2173, 513, 828, 832)
    endpoints = sorted({(p, A) for p, A, B in pairs_cross} | {(p, B) for p, A, B in pairs_cross})
    assert len(endpoints) == 559 and len({p for p, A in endpoints}) == 112
    Rval = {}
    for p, A in endpoints:
        assert (p - 1) % A == 0
        Rval[(p, A)] = R_root(A, p, roots[p])
    cross_records = []
    gaps = []
    for p, A, B in pairs_cross:
        ra = Rval[(p, A)]; rb = Rval[(p, B)]; gap = rb - ra
        assert gap >= 2, (p, A, B, ra, rb)
        gaps.append(gap)
        cross_records.append([p, A, B, ra, rb, gap])
    min_gap = min(gaps); assert min_gap == 2
    min_pairs = sorted([[p, A, B, Rval[(p, A)], Rval[(p, B)]] for p, A, B in pairs_cross if Rval[(p, B)] - Rval[(p, A)] == 2])
    assert min_pairs == sorted([[1483, 38, 114, 6, 8], [1777, 37, 111, 3, 5], [691, 23, 69, 6, 8], [829, 23, 69, 6, 8]])
    assert all(B == 3 * A for p, A, B, ra, rb in min_pairs)
    # five-element antichain details
    five = {}
    for p in (757, 1009, 1321):
        cp = [[A, B, Rval[(p, A)], Rval[(p, B)], Rval[(p, B)] - Rval[(p, A)]] for pp, A, B in pairs_cross if pp == p]
        five[str(p)] = {"M": M_all[str(p)], "cross_pairs": cp, "gaps": sorted([x[4] for x in cp])}
    assert five["757"]["cross_pairs"] == [] and five["757"]["M"] == [36, 54, 84, 126, 189]
    assert five["1009"]["M"] == [48, 72, 112, 126, 168]
    assert five["1009"]["cross_pairs"] == [[112, 336, 6, 116, 110], [112, 1008, 6, 1007, 1001]]
    assert five["1321"]["M"] == [60, 88, 110, 132, 165]
    assert five["1321"]["gaps"] == sorted([38, 1307, 74, 323, 1313, 287, 1277, 1181])
    print("Part A done", round(time.time() - t0, 2), "s endpoints", len(endpoints), "cross", len(cross_records), flush=True)
    # Part B: A121..160 scan for 91 A<=120 clean controls
    exc_cells = []
    for p in CLEAN91:
        for A in range(121, 161):
            if gcd_degree_poly(A, p) > (2 if A % 3 == 0 else 0):
                exc_cells.append([p, A, ord_mod(p, A)])
    assert len(exc_cells) == 24, len(exc_cells)
    removed_primes = sorted({c[0] for c in exc_cells}); assert len(removed_primes) == 22
    assert dict(collections.Counter(c[2] for c in exc_cells)) == {1: 21, 2: 2, 3: 1}
    for cell in ([557, 124, 2], [823, 129, 3], [1087, 128, 2]): assert cell in exc_cells
    nonsplit_primes = {557, 823, 1087}
    split_removed = [p for p in removed_primes if p not in nonsplit_primes]
    assert len(split_removed) == 19 and all(c[2] == 1 for c in exc_cells if c[0] in split_removed)
    assert S_all["557"][0] == 139 and S_all["823"][0] == 137 and S_all["1087"][0] == 181
    clean160 = sorted(set(CLEAN91) - set(removed_primes)); assert len(clean160) == 69
    clean_SM = {str(p): {"S": S_all[str(p)], "M": M_all[str(p)], "min": S_all[str(p)][0]} for p in clean160}
    mins = [S_all[str(p)][0] for p in clean160]
    assert min(mins) == 162 and max(mins) == 989 and min(mins) == 162
    assert [p for p in clean160 if S_all[str(p)][0] == 162] == [1459, 1783]
    assert [p for p in clean160 if S_all[str(p)][0] == 989] == [1979]
    ah = collections.Counter(len(M_all[str(p)]) for p in clean160)
    assert dict(ah) == {1: 58, 2: 10, 3: 1}
    assert M_all["1783"] == [162, 198, 297] and all(len(M_all[str(p)]) != 3 for p in clean160 if p != 1783)
    maxS = max(len(S_all[str(p)]) for p in clean160); assert maxS == 7
    assert [p for p in clean160 if len(S_all[str(p)]) == 7] == [1993]
    assert S_all["1993"] == [166, 249, 332, 498, 664, 996, 1992] and M_all["1993"] == [166, 249]
    assert S_all["653"][0] == 163 and M_all["653"] == [163] and S_all["347"][0] == 173 and M_all["347"] == [173]
    print("Part B done", round(time.time() - t0, 2), "s", flush=True)
    rows = {
        "task": "T-2246", "primes": PRIMES, "clean91": CLEAN91,
        "S_all": S_all, "total_split_orders": total_orders,
        "upward_pairs": {"total": total_pairs, "cross": cross, "both_3": both3, "neither_3": neither3},
        "endpoints_count": len(endpoints), "endpoint_primes": len({p for p, A in endpoints}),
        "R_endpoints": [[p, A, Rval[(p, A)]] for p, A in endpoints],
        "cross_pairs": cross_records, "min_gap": min_gap, "min_gap_pairs": min_pairs,
        "five_element_jumps": five,
        "clean121_160_exception_cells": exc_cells, "removed_primes": removed_primes,
        "split_removed_19": split_removed, "nonsplit_removed_3": sorted(nonsplit_primes),
        "clean160": clean160, "clean160_SM": clean_SM,
        "clean160_stats": {"min_order": min(mins), "max_min_order": max(mins),
                           "min162_primes": [1459, 1783], "max989_prime": 1979,
                           "antichain_hist": {str(k): v for k, v in sorted(ah.items())},
                           "unique_antichain3": {"p": 1783, "M": [162, 198, 297]},
                           "max_S": {"p": 1993, "size": 7, "S": S_all["1993"], "M": M_all["1993"]}},
    }
    out = os.path.join(HERE, "rows_t2246.json")
    json.dump(rows, open(out, "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print("wrote", out, os.path.getsize(out), "bytes; elapsed", round(time.time() - t0, 2), "s")


if __name__ == "__main__":
    main()
