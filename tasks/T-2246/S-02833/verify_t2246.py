#!/usr/bin/env python3
"""T-2246 stdlib verifier (reads only rows_t2246.json; no peer code executed).
Recomputes: split-order S(p) for all 257 primes p in [201,2000] over divisors
A>=2 of p-1; upward pairs and 3-divisibility classes; 559 endpoint R values,
513 cross-pair gaps, min-gap pairs and five-element jumps; fresh polynomial
A in [121,160] scan for the 91 A<=120 clean controls; clean(A<=160) S/M tables
and antichain statistics. Prints compact JSON (<6 KB), writes results_t2246.json."""
import collections, json, math, os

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
    while b: a, b = b, pmod_fast(a, b, p)
    return len(a) - 1


def R_root(A, p, g0):
    g = pow(g0, (p - 1) // A, p); u = 1; target = 1 if A % 2 == 0 else p - 1; cnt = 0
    for _ in range(A):
        if pow((u + 1) % p, A, p) == target: cnt += 1
        u = u * g % p
    return cnt


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2246.json"), encoding="ascii"))
    assert rows["task"] == "T-2246" and rows["primes"] == PRIMES and rows["clean91"] == CLEAN91
    # Part A: full divisor scan
    roots = {}; S_all = {}; total_orders = 0
    for p in PRIMES:
        g0 = primitive_root(p); inv = inv_table(p); roots[p] = g0
        sp = []
        for A in divisors_ge2(p - 1):
            if split_exc(A, p, g0, inv): sp.append(A)
        assert sp and sp[-1] == p - 1
        S_all[str(p)] = sp; total_orders += len(sp)
    assert total_orders == 1322 and rows["S_all"] == S_all and len(PRIMES) == 257
    total_pairs = cross = both3 = neither3 = 0; pairs_cross = []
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
    up = rows["upward_pairs"]
    assert up == {"total": 2173, "cross": 513, "both_3": 828, "neither_3": 832}
    endpoints = sorted({(p, A) for p, A, B in pairs_cross} | {(p, B) for p, A, B in pairs_cross})
    assert len(endpoints) == 559 and len({p for p, A in endpoints}) == 112
    Rval = {(p, A): R_root(A, p, roots[p]) for p, A in endpoints}
    assert rows["R_endpoints"] == [[p, A, Rval[(p, A)]] for p, A in endpoints]
    cross_records = []; gaps = []
    for p, A, B in pairs_cross:
        ra = Rval[(p, A)]; rb = Rval[(p, B)]; gap = rb - ra
        assert gap >= 2
        gaps.append(gap); cross_records.append([p, A, B, ra, rb, gap])
    assert rows["cross_pairs"] == cross_records and min(gaps) == 2 and rows["min_gap"] == 2
    min_pairs = sorted([[p, A, B, Rval[(p, A)], Rval[(p, B)]] for p, A, B in pairs_cross if Rval[(p, B)] - Rval[(p, A)] == 2])
    assert min_pairs == sorted([[1483, 38, 114, 6, 8], [1777, 37, 111, 3, 5], [691, 23, 69, 6, 8], [829, 23, 69, 6, 8]])
    assert rows["min_gap_pairs"] == min_pairs and all(B == 3 * A for p, A, B, ra, rb in min_pairs)
    five = {}
    for p in (757, 1009, 1321):
        sp = S_all[str(p)]; M = antichain(sp)
        cp = [[A, B, Rval[(p, A)], Rval[(p, B)], Rval[(p, B)] - Rval[(p, A)]] for pp, A, B in pairs_cross if pp == p]
        five[str(p)] = {"M": M, "cross_pairs": cp, "gaps": sorted([x[4] for x in cp])}
    assert five["757"]["M"] == [36, 54, 84, 126, 189] and five["757"]["cross_pairs"] == []
    assert five["1009"]["M"] == [48, 72, 112, 126, 168]
    assert five["1009"]["cross_pairs"] == [[112, 336, 6, 116, 110], [112, 1008, 6, 1007, 1001]]
    assert five["1321"]["M"] == [60, 88, 110, 132, 165]
    assert five["1321"]["gaps"] == sorted([38, 1307, 74, 323, 1313, 287, 1277, 1181])
    assert rows["five_element_jumps"] == five
    # Part B: fresh A121..160 scan for CLEAN91
    exc_cells = []
    for p in CLEAN91:
        for A in range(121, 161):
            if gcd_degree_poly(A, p) > (2 if A % 3 == 0 else 0):
                exc_cells.append([p, A, ord_mod(p, A)])
    assert len(exc_cells) == 24 and rows["clean121_160_exception_cells"] == exc_cells
    removed = sorted({c[0] for c in exc_cells}); assert len(removed) == 22 and rows["removed_primes"] == removed
    assert dict(collections.Counter(c[2] for c in exc_cells)) == {1: 21, 2: 2, 3: 1}
    for cell in ([557, 124, 2], [823, 129, 3], [1087, 128, 2]): assert cell in exc_cells
    split_removed = [p for p in removed if p not in {557, 823, 1087}]
    assert len(split_removed) == 19 and rows["split_removed_19"] == split_removed
    assert S_all["557"][0] == 139 and S_all["823"][0] == 137 and S_all["1087"][0] == 181
    clean160 = sorted(set(CLEAN91) - set(removed)); assert len(clean160) == 69 and rows["clean160"] == clean160
    clean_SM = {str(p): {"S": S_all[str(p)], "M": antichain(S_all[str(p)]), "min": S_all[str(p)][0]} for p in clean160}
    assert rows["clean160_SM"] == clean_SM
    mins = [clean_SM[str(p)]["min"] for p in clean160]
    assert min(mins) == 162 and max(mins) == 989
    assert [p for p in clean160 if clean_SM[str(p)]["min"] == 162] == [1459, 1783]
    assert [p for p in clean160 if clean_SM[str(p)]["min"] == 989] == [1979]
    ah = collections.Counter(len(clean_SM[str(p)]["M"]) for p in clean160)
    assert dict(ah) == {1: 58, 2: 10, 3: 1}
    assert clean_SM["1783"]["M"] == [162, 198, 297] and all(len(clean_SM[str(p)]["M"]) != 3 for p in clean160 if p != 1783)
    maxS = max(len(clean_SM[str(p)]["S"]) for p in clean160); assert maxS == 7
    assert [p for p in clean160 if len(clean_SM[str(p)]["S"]) == 7] == [1993]
    assert clean_SM["1993"]["S"] == [166, 249, 332, 498, 664, 996, 1992] and clean_SM["1993"]["M"] == [166, 249]
    assert clean_SM["653"]["min"] == 163 and clean_SM["653"]["M"] == [163]
    assert clean_SM["347"]["min"] == 173 and clean_SM["347"]["M"] == [173]
    stats = rows["clean160_stats"]
    assert stats["min_order"] == 162 and stats["max_min_order"] == 989 and stats["min162_primes"] == [1459, 1783]
    assert stats["max989_prime"] == 1979 and stats["antichain_hist"] == {"1": 58, "2": 10, "3": 1}
    assert stats["unique_antichain3"] == {"p": 1783, "M": [162, 198, 297]}
    assert stats["max_S"] == {"p": 1993, "size": 7, "S": [166, 249, 332, 498, 664, 996, 1992], "M": [166, 249]}
    summary = {
        "ok": True, "task": "T-2246",
        "partA": {"primes": 257, "split_orders": 1322, "upward_pairs": 2173, "cross_pairs": 513,
                  "both_3_pairs": 828, "neither_3_pairs": 832, "unique_endpoints": 559,
                  "endpoint_primes": 112, "min_gap": 2,
                  "min_gap_pairs": min_pairs, "all_gaps_ge_2": True,
                  "no_S_order_fails_threshold": True,
                  "five_element_details": {"757": {"M": [36, 54, 84, 126, 189], "cross_count": 0},
                                           "1009": {"M": [48, 72, 112, 126, 168], "cross_pairs": [[112, 336, 6, 116], [112, 1008, 6, 1007]], "gaps": [110, 1001]},
                                           "1321": {"M": [60, 88, 110, 132, 165], "cross_count": 8, "gaps_sorted": sorted([38, 1307, 74, 323, 1313, 287, 1277, 1181])}}},
        "partB": {"clean91": 91, "A121_160_checks": 91 * 40, "exception_cells": 24, "removed_primes": 22,
                  "degree_hist": {"1": 21, "2": 2, "3": 1}, "nonsplit_removed": [[557, 124, 2], [823, 129, 3], [1087, 128, 2]],
                  "split_removed_count": 19, "clean160": 69,
                  "clean160_min_range": [162, 989], "min162_primes": [1459, 1783], "max989_prime": 1979,
                  "antichain_size_hist": {"1": 58, "2": 10, "3": 1}, "unique_3_antichain": {"p": 1783, "M": [162, 198, 297]},
                  "max_S": {"p": 1993, "size": 7, "S": [166, 249, 332, 498, 664, 996, 1992], "M": [166, 249]},
                  "examples": {"653": {"min": 163, "M": [163]}, "347": {"min": 173, "M": [173]}}},
        "verdict": {"outcome": "supports", "all_predictions_matched": True,
                    "reason": "all 257-prime divisor scan counts, 2,173 upward pairs (513 cross+828 both3+832 neither), 559 endpoint R values, 513 cross gaps>=2, four min-gap-2 B=3A pairs, 0/2/8 cross details at 757/1009/1321, fresh A121..160 scan 24 cells/22 removed/69 clean, and clean160 antichain statistics all match",
                    "scope": "uniform independent-unit fold idealisation; data-only; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2246.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
