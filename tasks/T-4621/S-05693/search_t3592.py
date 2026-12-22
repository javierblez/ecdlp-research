#!/usr/bin/env python3
"""T-3592 search (pure stdlib): local search on M(S)^2 for sparse m-step walks on Z/rZ.

Usage: search_t3592.py <r> <m> <first_run> <last_run_exclusive> [evaluations=20000] > runs.jsonl

Search (one run): start from a seeded random m-set.  Round: 48 random single swaps
(a in S, x not in S) are scored on the current 16 peak frequencies (largest
|L_k + w^{kx} - w^{ka}|^2 over the peaks); the 4 with the smallest score are evaluated
exactly over the half spectrum (incremental update of the current spectrum); the best is
accepted if it lowers M^2.  After 3 fruitless rounds: a random-swap kick.  After 20 kicks
without a new best: restart from the best set.  After 4000 evaluations without a new best:
a fresh random start.  The budget is 20000 exact evaluations.  The best set of the run is
reported with its M^2 recomputed from scratch.
"""
import cmath
import json
import random
import sys

PROPOSALS = 48
EVALS_PER_ROUND = 4
TOP_T = 16
K_FRUITLESS = 3
KICKS_BEFORE_RESTART = 20
STALL_EVALS = 4000


def root_table(r):
    """w^j for j in Z/rZ."""
    w = cmath.exp(2j * cmath.pi / r)
    tab = [1 + 0j]
    for _ in range(r - 1):
        tab.append(tab[-1] * w)
    return tab


def element_table(r, half, x):
    wx = cmath.exp(2j * cmath.pi * x / r)
    out = [1 + 0j]
    z = 1 + 0j
    for _ in range(half):
        z *= wx
        out.append(z)
    return out


def from_scratch(r, half, tab, S):
    L = [0j] * (half + 1)
    for a in S:
        for k in range(1, half + 1):
            L[k] += tab[(k * a) % r]
    return L


def m2_of(L, m):
    best = 0.0
    for k in range(1, len(L)):
        v = L[k]
        v = v.real * v.real + v.imag * v.imag
        if v > best:
            best = v
    return best / (m * m)


def peak_indices(L):
    top = []
    for k in range(1, len(L)):
        v = L[k]
        p = v.real * v.real + v.imag * v.imag
        if len(top) < TOP_T or p > top[-1][0]:
            top.append((p, k))
            top.sort(reverse=True)
            del top[TOP_T:]
    return [k for _, k in top]


def search(r, m, rng, budget):
    half = (r - 1) // 2
    tab = root_table(r)
    cache = {}

    def table(x):
        t = cache.get(x)
        if t is None:
            t = element_table(r, half, x)
            cache[x] = t
        return t

    def random_set():
        return rng.sample(range(r), m)

    S = random_set()
    inS = set(S)
    L = from_scratch(r, half, tab, S)
    cur = m2_of(L, m)
    bestS, best = S[:], cur
    evals = kicks = fruitless = since_best = restarts = fresh = improvements = 0
    while evals < budget:
        peaks = peak_indices(L)
        cands = []
        for _ in range(PROPOSALS):
            a = S[rng.randrange(m)]
            x = rng.randrange(r)
            while x in inS:
                x = rng.randrange(r)
            ta, tx = table(a), table(x)
            sc = 0.0
            for k in peaks:
                v = L[k] - ta[k] + tx[k]
                p = v.real * v.real + v.imag * v.imag
                if p > sc:
                    sc = p
            if len(cands) < EVALS_PER_ROUND:
                cands.append((sc, a, x))
                cands.sort(reverse=True)
            elif sc < cands[0][0]:
                cands[0] = (sc, a, x)
                cands.sort(reverse=True)
        bv, ba, bx = None, None, None
        for _, a, x in cands:
            ta, tx = table(a), table(x)
            bestv = 0.0
            for l, da, dx in zip(L, ta, tx):
                v = l - da + dx
                p = v.real * v.real + v.imag * v.imag
                if p > bestv:
                    bestv = p
            evals += 1
            if bv is None or bestv < bv:
                bv, ba, bx = bestv, a, x
        bv /= m * m
        if bv < cur - 1e-15:
            ta, tx = table(ba), table(bx)
            L = [l - da + dx for l, da, dx in zip(L, ta, tx)]
            cur = bv
            improvements += 1
            S[S.index(ba)] = bx
            inS.discard(ba)
            inS.add(bx)
            if cur < best - 1e-15:
                best, since_best = cur, evals
                bestS = S[:]
            fruitless = 0
            continue
        fruitless += 1
        if fruitless >= K_FRUITLESS:
            fruitless = 0
            kicks += 1
            if kicks % KICKS_BEFORE_RESTART == 0:
                inS, S = set(bestS), bestS[:]
                L = from_scratch(r, half, tab, S)
                cur = best
                restarts += 1
            else:
                a = S[rng.randrange(m)]
                x = rng.randrange(r)
                while x in inS:
                    x = rng.randrange(r)
                ta, tx = table(a), table(x)
                L = [l - da + dx for l, da, dx in zip(L, ta, tx)]
                S[S.index(a)] = x
                inS.discard(a)
                inS.add(x)
                cur = m2_of(L, m)
        if evals - since_best >= STALL_EVALS:
            S = random_set()
            inS = set(S)
            L = from_scratch(r, half, tab, S)
            cur = m2_of(L, m)
            since_best = evals
            fresh += 1
    return {"best_set": sorted(bestS), "M2_search": best, "evaluations": evals, "improvements": improvements,
            "kicks": kicks, "restarts": restarts, "fresh_starts": fresh}


def main():
    r, m, first, last = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    budget = int(sys.argv[5]) if len(sys.argv) > 5 else 20000
    half = (r - 1) // 2
    tab = root_table(r)
    for run in range(first, last):
        rng = random.Random((r * 1000003 + m) * 1000003 + run)
        res = search(r, m, rng, budget)
        L = from_scratch(r, half, tab, res["best_set"])
        res.update({"r": r, "m": m, "run": run, "M2": m2_of(L, m)})
        print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main()
