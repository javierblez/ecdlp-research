#!/usr/bin/env python3
"""Exact weighted shared-secret allocation and adaptive game-tree computation."""
from fractions import Fraction
from functools import lru_cache
from itertools import product

WEIGHT_VALUES = (1, 2, 3, 7)
CASES = [
    {"name": "M3_5_7_11_N35", "r": (5, 7, 11), "N": 35},
    {"name": "M3_5_7_11_N50", "r": (5, 7, 11), "N": 50},
    {"name": "M3_5_7_11_N77", "r": (5, 7, 11), "N": 77},
    {"name": "M3_7_11_13_N77", "r": (7, 11, 13), "N": 77},
    {"name": "M3_7_11_13_N385", "r": (7, 11, 13), "N": 385},
    {"name": "M3_7_11_13_N1000", "r": (7, 11, 13), "N": 1000},
    {"name": "M4_5_7_11_13_N77", "r": (5, 7, 11, 13), "N": 77},
    {"name": "M4_5_7_11_13_N385", "r": (5, 7, 11, 13), "N": 385},
    {"name": "M4_5_7_11_13_N1000", "r": (5, 7, 11, 13), "N": 1000},
]

def coverage_residues(model, q, r):
    if model == "collision":
        k = min(r, 1 + 3 * q + q * (q - 1) // 2)
        return frozenset(range(k))
    if model == "bsgs":
        baby = q // 2
        giant = q - baby
        return frozenset((j + k * baby) % r for j in range(baby) for k in range(giant))
    raise ValueError(model)

def useful_qs(model, r):
    values = []
    q = 0
    while True:
        values.append(q)
        if len(coverage_residues(model, q, r)) == r:
            return values
        q += 1

def group_maps(case, model):
    N = case["N"]
    result = []
    for r in case["r"]:
        per_q = []
        for q in useful_qs(model, r):
            covered = coverage_residues(model, q, r)
            seq = []
            for n in range(N):
                residue = n % r
                seq.append(residue if residue in covered else r)
            per_q.append(tuple(seq))
        result.append(per_q)
    return result

def success_count(maps, allocation):
    return len(set(zip(*(maps[i][q] for i, q in enumerate(allocation)))))

def success_count_slow(maps, allocation):
    classes = {}
    N = len(maps[0][0])
    for n in range(N):
        key = tuple(maps[i][q][n] for i, q in enumerate(allocation))
        classes.setdefault(key, n)
    assert all(0 <= n < N for n in classes.values())
    return len(classes)

def allocations(maps, weights, budget):
    M = len(maps)
    def rec(i, remaining, prefix):
        if i == M:
            yield tuple(prefix), sum(weights[j] * prefix[j] for j in range(M))
            return
        for q in range(len(maps[i])):
            cost = weights[i] * q
            if cost > remaining:
                break
            prefix.append(q)
            yield from rec(i + 1, remaining - cost, prefix)
            prefix.pop()
    yield from rec(0, budget, [])

def frontier(case, model, weights, budget=24):
    maps = group_maps(case, model)
    best_num = -1
    best_q = None
    rows = []
    # The maximum-budget enumeration also supplies every smaller budget.
    all_rows = []
    for q, cost in allocations(maps, weights, budget):
        wins = success_count(maps, q)
        all_rows.append((cost, wins, q))
    for b in range(budget + 1):
        candidates = [row for row in all_rows if row[0] <= b]
        best = max(candidates, key=lambda row: (row[1], -row[0], tuple(-x for x in row[2])))
        rows.append({"budget": b, "cost": best[0], "success_num": best[1], "q": best[2]})
    return rows, maps, all_rows

def initial_classes(maps, N):
    groups = {}
    for n in range(N):
        key = tuple(group[0][n] for group in maps)
        groups.setdefault(key, 0)
        groups[key] |= 1 << n
    return list(groups.values())

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit

def adaptive_optimum(case, weights, budget):
    """Optimal exact success count over all adaptive group-choice game trees."""
    maps = group_maps(case, "collision")
    M = len(maps)
    N = case["N"]
    @lru_cache(None)
    def value(mask, q, remaining):
        best = 1  # One correct guess for this observation equivalence class.
        for i in range(M):
            if q[i] + 1 >= len(maps[i]) or weights[i] > remaining:
                continue
            qnew = list(q)
            qnew[i] += 1
            qnew = tuple(qnew)
            children = {}
            for n in bits(mask):
                outcome = maps[i][qnew[i]][n]
                children.setdefault(outcome, 0)
                children[outcome] |= 1 << n
            if len(children) == 1:
                continue  # No information; spending this query cannot improve the value.
            score = sum(value(child, qnew, remaining - weights[i]) for child in children.values())
            best = max(best, score)
        return best
    q0 = (0,) * M
    return sum(value(mask, q0, budget) for mask in initial_classes(maps, N))

def adaptive_optimum_bruteforce(case, weights, budget):
    """Independent no-memo, no-pruning exhaustive game-tree evaluation for small B."""
    maps = group_maps(case, "collision")
    M = len(maps)
    def value(mask, q, remaining):
        best = 1
        for i in range(M):
            if q[i] + 1 >= len(maps[i]) or weights[i] > remaining:
                continue
            qnew = list(q)
            qnew[i] += 1
            qnew = tuple(qnew)
            children = {}
            for n in bits(mask):
                outcome = maps[i][qnew[i]][n]
                children.setdefault(outcome, 0)
                children[outcome] |= 1 << n
            score = sum(value(child, qnew, remaining - weights[i]) for child in children.values())
            best = max(best, score)
        return best
    q0 = (0,) * M
    return sum(value(mask, q0, budget) for mask in initial_classes(maps, case["N"]))

if __name__ == "__main__":
    import time
    case = CASES[0]
    for weights in [(1, 1, 1), (2, 1, 3), (7, 2, 1)]:
        start = time.monotonic()
        values = [adaptive_optimum(case, weights, b) for b in range(7)]
        print(weights, values, "seconds", time.monotonic() - start)
        for b in range(4):
            assert adaptive_optimum_bruteforce(case, weights, b) == values[b]
