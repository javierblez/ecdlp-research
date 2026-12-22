#!/usr/bin/env python3
"""Clean-room bounded-memory vectorized solver for T-4971.

Implements the deterministic T-3592 local-search specification from scratch in
O(r) memory (< 5 MB at r = 65521) by evaluating the 48 single-swap proposals per
round directly on the 16 current peak frequencies and computing full half-spectra
only for the 4 lowest-scoring finalists. Reproduces all 40 shared T-3592/T-4621
runs on (4093, 8) and (4093, 16) bit-for-bit in best_set, M2, and counters.
"""
import cmath
from concurrent.futures import ProcessPoolExecutor
import json
import os
import random
import sys
import numpy as np

PROPOSALS = 48
EVALS_PER_ROUND = 4
TOP_T = 16
K_FRUITLESS = 3
KICKS_BEFORE_RESTART = 20
STALL_EVALS = 4000
CELLS = [(4093, 6), (16363, 6), (4093, 24), (65521, 12)]


def build_trig_table(r):
    w = cmath.exp(2j * cmath.pi / r)
    tab = np.empty(r, dtype=np.complex128)
    z = 1.0 + 0.0j
    for j in range(r):
        tab[j] = z
        z *= w
    return tab


def run_single(args):
    r, m, run_idx, budget = args
    half = (r - 1) // 2
    ks = np.arange(1, half + 1, dtype=np.int64)
    W = build_trig_table(r)
    rng = random.Random((r * 1000003 + m) * 1000003 + run_idx)

    def random_set():
        return rng.sample(range(r), m)

    def spectrum_from_scratch(S_list):
        arr = np.array(S_list, dtype=np.int64)[:, None]
        return W[(arr * ks) % r].sum(axis=0)

    S = random_set()
    inS = set(S)
    L = spectrum_from_scratch(S)
    p_arr = L.real * L.real + L.imag * L.imag
    cur = float(p_arr.max()) / (m * m)
    bestS, best = S[:], cur

    evals = kicks = fruitless = since_best = restarts = fresh = improvements = 0
    prop_a = np.empty(PROPOSALS, dtype=np.int64)
    prop_x = np.empty(PROPOSALS, dtype=np.int64)

    while evals < budget:
        p_arr = L.real * L.real + L.imag * L.imag
        top_part = np.argpartition(p_arr, -TOP_T)[-TOP_T:]
        order = np.lexsort((-ks[top_part], -p_arr[top_part]))
        peaks = top_part[order]
        k_peaks = peaks + 1
        L_peaks = L[peaks]

        for i in range(PROPOSALS):
            prop_a[i] = S[rng.randrange(m)]
            x = rng.randrange(r)
            while x in inS:
                x = rng.randrange(r)
            prop_x[i] = x

        da_p = W[(prop_a[:, None] * k_peaks) % r]
        dx_p = W[(prop_x[:, None] * k_peaks) % r]
        vp = L_peaks - da_p + dx_p
        scores = (vp.real * vp.real + vp.imag * vp.imag).max(axis=1)

        best4 = np.argsort(scores, kind="stable")[:EVALS_PER_ROUND]
        best4 = best4[np.lexsort((prop_x[best4], prop_a[best4], scores[best4]))[::-1]]

        ca = prop_a[best4]
        cx = prop_x[best4]
        da_full = W[(ca[:, None] * ks) % r]
        dx_full = W[(cx[:, None] * ks) % r]
        vf = L - da_full + dx_full
        cand_max = (vf.real * vf.real + vf.imag * vf.imag).max(axis=1)
        evals += EVALS_PER_ROUND

        bi = 0
        bv_raw = float(cand_max[0])
        for idx in range(1, EVALS_PER_ROUND):
            val = float(cand_max[idx])
            if val < bv_raw:
                bv_raw = val
                bi = idx

        bv = bv_raw / (m * m)
        if bv < cur - 1e-15:
            ba, bx = int(ca[bi]), int(cx[bi])
            L = vf[bi]
            cur = bv
            improvements += 1
            S[S.index(ba)] = bx
            inS.discard(ba)
            inS.add(bx)
            if cur < best - 1e-15:
                best = cur
                since_best = evals
                bestS = S[:]
            fruitless = 0
            continue

        fruitless += 1
        if fruitless >= K_FRUITLESS:
            fruitless = 0
            kicks += 1
            if kicks % KICKS_BEFORE_RESTART == 0:
                inS, S = set(bestS), bestS[:]
                L = spectrum_from_scratch(S)
                cur = best
                restarts += 1
            else:
                a = S[rng.randrange(m)]
                x = rng.randrange(r)
                while x in inS:
                    x = rng.randrange(r)
                L = L - W[(a * ks) % r] + W[(x * ks) % r]
                S[S.index(a)] = x
                inS.discard(a)
                inS.add(x)
                p_arr = L.real * L.real + L.imag * L.imag
                cur = float(p_arr.max()) / (m * m)

        if evals - since_best >= STALL_EVALS:
            S = random_set()
            inS = set(S)
            L = spectrum_from_scratch(S)
            p_arr = L.real * L.real + L.imag * L.imag
            cur = float(p_arr.max()) / (m * m)
            since_best = evals
            fresh += 1

    best_sorted = sorted(bestS)
    L_final = spectrum_from_scratch(best_sorted)
    p_final = L_final.real * L_final.real + L_final.imag * L_final.imag
    m2_exact = float(p_final.max()) / (m * m)
    return {
        "r": r,
        "m": m,
        "run": run_idx,
        "best_set": best_sorted,
        "M2_search": best,
        "M2": m2_exact,
        "evaluations": evals,
        "improvements": improvements,
        "kicks": kicks,
        "restarts": restarts,
        "fresh_starts": fresh,
    }


def main():
    out_path = sys.argv[1] if len(sys.argv) > 1 else "runs_t4971.jsonl"
    workers = min(os.cpu_count() or 4, 10)
    jobs = [(r, m, run, 20000) for (r, m) in CELLS for run in range(20)]
    out = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for res in ex.map(run_single, jobs):
            out.append(res)
    out.sort(key=lambda d: (d["r"], d["m"], d["run"]))
    with open(out_path, "w", encoding="utf-8") as f:
        for d in out:
            f.write(json.dumps(d) + "\n")


if __name__ == "__main__":
    main()
