#!/usr/bin/env python3
"""Independent pure-Python stdlib exact-rational verifier for T-2384 (T-0001:R61):
Exact small-r optima for non-uniform and DORS conditional-leakage generic-group ECDLP.

Computes exact Fraction optima (zero floating-point approximation in any bound check) over:
  - Prime orders r in {5, 7, 11, 13, 17, 19}
  - Query budgets T in {0, 1, 2, 3, 4}
  - Distributions: uniform, heavy_atom (1/3 at x=0), zipf (1/(k+1)), geometric (2^-k)
  - Noisy binary side-channel Y = (x mod 2) XOR Ber(eps) for eps in {0, 1/8, 1/4, 1/2}
Evaluates BOTH Model A (binary add/sub from {(1,0),(0,1)}) and Model B (binary add/sub + unary
negation -u), compares against all T-2380 / S-02999 Lean 4 upper bounds (top-K mass, min-entropy,
Renyi-2 Cauchy-Schwarz, heavy-atom residual, and DORS conditional min-entropy), verifies exact
adaptive == non-adaptive equivalence via full equivalence-partition game-tree DP on r in {5,7,11},
T in {0..3} for both single distributions and DORS posteriors, and prints compact JSON (< 6 KB).
"""
import json
import math
import sys
import time
from fractions import Fraction

PRIMES = (5, 7, 11, 13, 17, 19)
TS = (0, 1, 2, 3, 4)
EPS_LIST = (Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2))


def shoup_k(t: int) -> int:
    return 1 + (t + 2) * (t + 1) // 2


def make_distributions(r: int):
    # 1. Uniform
    unif = [Fraction(1, r) for _ in range(r)]
    # 2. Heavy-atom (1/3 at x=0, uniform 2/(3*(r-1)) on x=1..r-1)
    heavy = [Fraction(1, 3)] + [Fraction(2, 3 * (r - 1)) for _ in range(r - 1)]
    # 3. Harmonic / Zipf: mu(k) proportional to 1/(k+1)
    z_raw = [Fraction(1, k + 1) for k in range(r)]
    z_sum = sum(z_raw, Fraction(0))
    zipf = [w / z_sum for w in z_raw]
    # 4. Geometric: mu(k) = 2^(r-1-k) / (2^r - 1)
    g_den = (1 << r) - 1
    geom = [Fraction(1 << (r - 1 - k), g_den) for k in range(r)]
    for d in (unif, heavy, zipf, geom):
        assert sum(d, Fraction(0)) == 1
        assert all(w >= 0 for w in d)
    return {"uniform": unif, "heavy_atom": heavy, "zipf": zipf, "geometric": geom}


def bfs_root_masks(r: int, t_max: int, allow_neg: bool = False):
    """Exact BFS of reachable linear-form sets from {(1,0), (0,1)} under binary add/sub (mod r),
    optionally with unary negation (-a, -b). Returns (state_counts, masks_by_T)."""
    inv = [0] + [pow(b, -1, r) for b in range(1, r)]

    def coll_mask(forms):
        fl = list(forms)
        m = 0
        n = len(fl)
        for i in range(n):
            a1, b1 = fl[i]
            for j in range(i + 1, n):
                a2, b2 = fl[j]
                db = (b1 - b2) % r
                if db != 0:
                    m |= 1 << (((a2 - a1) % r) * inv[db] % r)
        return m

    init = frozenset([(1 % r, 0), (0, 1 % r)])
    levels = [{init}]
    masks_by_t = [{coll_mask(init)}]
    for _ in range(1, t_max + 1):
        nxt = set()
        for st in levels[-1]:
            fl = list(st)
            n = len(fl)
            for i in range(n):
                a1, b1 = fl[i]
                if allow_neg:
                    fneg = ((-a1) % r, (-b1) % r)
                    if fneg not in st:
                        nxt.add(st | {fneg})
                for j in range(i, n):
                    a2, b2 = fl[j]
                    for fn in (
                        ((a1 + a2) % r, (b1 + b2) % r),
                        ((a1 - a2) % r, (b1 - b2) % r),
                        ((a2 - a1) % r, (b2 - b1) % r),
                    ):
                        if fn not in st:
                            nxt.add(st | {fn})
        levels.append(nxt)
        masks_by_t.append({coll_mask(st) for st in nxt})
    return [len(L) for L in levels], masks_by_t


def exact_opt_from_masks(weights, masks):
    """Given nonnegative rational weights (need not sum to 1, e.g. joint row P(X=x, Y=y))
    and reachable collision-root bitmasks, compute exact maximum recovered mass:
      max_{m in masks} (sum_{x in m} w[x] + max_{x not in m} w[x])."""
    r = len(weights)
    best = Fraction(0)
    for m in masks:
        s = Fraction(0)
        rem_max = Fraction(0)
        for x in range(r):
            if (m >> x) & 1:
                s += weights[x]
            else:
                if weights[x] > rem_max:
                    rem_max = weights[x]
        val = s + rem_max
        if val > best:
            best = val
    return best


def top_k_mass(weights, k: int) -> Fraction:
    s = sorted(weights, reverse=True)
    return sum(s[: min(k, len(s))], Fraction(0))


def adaptive_game_tree_dp(r: int, weights, t_max: int, allow_neg: bool = False):
    """Full equivalence-partition adaptive game-tree DP verifying adaptive == non-adaptive
    directly on the exact group-oracle observation tree (no single-branch assumption)."""
    memo = {}

    def solve(forms, rem, alive_mask):
        if alive_mask == 0:
            return Fraction(0)
        if rem == 0:
            return max(weights[x] for x in range(r) if (alive_mask >> x) & 1)
        key = (forms, rem, alive_mask)
        if key in memo:
            return memo[key]
        best = max(weights[x] for x in range(r) if (alive_mask >> x) & 1)
        fl = list(forms)
        n = len(fl)
        cands = set()
        for i in range(n):
            a1, b1 = fl[i]
            if allow_neg:
                fneg = ((-a1) % r, (-b1) % r)
                if fneg not in forms:
                    cands.add(fneg)
            for j in range(i, n):
                a2, b2 = fl[j]
                for fn in (
                    ((a1 + a2) % r, (b1 + b2) % r),
                    ((a1 - a2) % r, (b1 - b2) % r),
                    ((a2 - a1) % r, (b2 - b1) % r),
                ):
                    if fn not in forms:
                        cands.add(fn)
        for fn in cands:
            parts = {}
            fa, fb = fn
            for x in range(r):
                if not ((alive_mask >> x) & 1):
                    continue
                vf = (fa + fb * x) % r
                obs = 0
                for idx, (a1, b1) in enumerate(fl):
                    if (a1 + b1 * x) % r == vf:
                        obs |= 1 << idx
                parts[obs] = parts.get(obs, 0) | (1 << x)
            val = Fraction(0)
            nst = forms | {fn}
            for pm in parts.values():
                val += solve(nst, rem - 1, pm)
            if val > best:
                best = val
        memo[key] = best
        return best

    init = frozenset([(1 % r, 0), (0, 1 % r)])
    alive_no_coll = ((1 << r) - 1) ^ (1 << 1)
    return [weights[1] + solve(init, t, alive_no_coll) for t in range(t_max + 1)]


def run_all(verbose: bool = False):
    t0 = time.perf_counter()
    max_roots_by_r = {}
    model_b_max_roots_match = True
    model_b_single_equals_a = True
    model_b_dors_diffs = 0
    single_cells_checked = 0
    dors_cells_checked = 0
    all_bounds_hold = True
    strict_gap_cells = 0
    dors_monotone_all = True
    adapt_nonadapt_single_checks = 0
    adapt_nonadapt_dors_checks = 0

    detail = {"single": {}, "dors": {}, "max_roots": {}, "state_counts_a": {}, "state_counts_b": {}, "model_b_dors_diffs": []}
    gap_summary = {d: {"max_gap": 0.0, "max_gap_at": None, "n_strict_gap": 0} for d in ("uniform", "heavy_atom", "zipf", "geometric")}
    headline_r19 = {}
    dors_r19 = {}

    for r in PRIMES:
        cnt_a, masks_a = bfs_root_masks(r, 4, allow_neg=False)
        cnt_b, masks_b = bfs_root_masks(r, 4, allow_neg=True)
        mr_a = [max(bin(m).count("1") for m in ms) for ms in masks_a]
        mr_b = [max(bin(m).count("1") for m in ms) for ms in masks_b]
        if mr_a != mr_b:
            model_b_max_roots_match = False
        max_roots_by_r[str(r)] = mr_a
        detail["max_roots"][str(r)] = mr_a
        detail["state_counts_a"][str(r)] = cnt_a
        detail["state_counts_b"][str(r)] = cnt_b

        dists = make_distributions(r)
        detail["single"][str(r)] = {}

        # Full game-tree adaptive == non-adaptive check on r in {5, 7, 11}, T in {0..3}
        if r in (5, 7, 11):
            for dname, mu in dists.items():
                ad_vals = adaptive_game_tree_dp(r, mu, 3, allow_neg=False)
                for t in range(4):
                    na_val = exact_opt_from_masks(mu, masks_a[t])
                    assert ad_vals[t] == na_val, f"Adaptive mismatch r={r} {dname} T={t}: {ad_vals[t]} != {na_val}"
                    adapt_nonadapt_single_checks += 1
            for eps in EPS_LIST:
                row0 = [Fraction(1 - eps, r) if (x % 2 == 0) else Fraction(eps, r) for x in range(r)]
                row1 = [Fraction(1 - eps, r) if (x % 2 == 1) else Fraction(eps, r) for x in range(r)]
                ad0 = adaptive_game_tree_dp(r, row0, 3, allow_neg=False)
                ad1 = adaptive_game_tree_dp(r, row1, 3, allow_neg=False)
                for t in range(4):
                    na0 = exact_opt_from_masks(row0, masks_a[t])
                    na1 = exact_opt_from_masks(row1, masks_a[t])
                    assert ad0[t] == na0 and ad1[t] == na1
                    adapt_nonadapt_dors_checks += 1

        # Evaluate all 4 single distributions across T = 0..4 (Model A and Model B)
        for dname, mu in dists.items():
            p_max = max(mu)
            cp = sum((w * w for w in mu), Fraction(0))
            p_tail = max(mu[1:])  # tail bound outside heavy atom H = {0}
            detail["single"][str(r)][dname] = {}
            for t in TS:
                K = shoup_k(t)
                opt_a = exact_opt_from_masks(mu, masks_a[t])
                opt_b = exact_opt_from_masks(mu, masks_b[t])
                if opt_a != opt_b:
                    model_b_single_equals_a = False
                topk = top_k_mass(mu, K)
                min_ent_bnd = min(Fraction(1), Fraction(K) * p_max)
                renyi2_sq_bnd = Fraction(K) * cp
                heavy_res_bnd = min(Fraction(1), mu[0] + Fraction(K) * p_tail)

                # Exact rational verification of ALL T-2380 / S-02999 Lean 4 bounds
                assert opt_a <= opt_b <= topk, f"topK violated r={r} {dname} T={t}"
                assert topk <= min_ent_bnd, f"min_ent violated r={r} {dname} T={t}"
                assert opt_b * opt_b <= renyi2_sq_bnd, f"renyi2 violated r={r} {dname} T={t}"
                assert opt_b <= heavy_res_bnd, f"heavy_res violated r={r} {dname} T={t}"
                single_cells_checked += 1

                gap = topk - opt_a
                if gap > 0:
                    strict_gap_cells += 1
                    gap_summary[dname]["n_strict_gap"] += 1
                    gf = float(gap)
                    if gf > gap_summary[dname]["max_gap"]:
                        gap_summary[dname]["max_gap"] = round(gf, 6)
                        gap_summary[dname]["max_gap_at"] = f"r{r}_T{t}"

                rec = {
                    "opt": str(opt_a),
                    "opt_b": str(opt_b),
                    "opt_f": round(float(opt_a), 6),
                    "topk": str(topk),
                    "topk_f": round(float(topk), 6),
                    "gap": str(gap),
                    "gap_f": round(float(gap), 6),
                    "min_ent": str(min_ent_bnd),
                    "renyi2_f": round(min(1.0, math.sqrt(float(renyi2_sq_bnd))), 6),
                    "heavy_res": str(heavy_res_bnd),
                }
                detail["single"][str(r)][dname][str(t)] = rec
                if r == 19:
                    headline_r19.setdefault(dname, {})[str(t)] = [
                        rec["opt_f"], rec["topk_f"], rec["gap_f"], rec["renyi2_f"]
                    ]

        # Evaluate DORS noisy binary side-channel Y = (x mod 2) XOR Ber(eps), eps in {0, 1/8, 1/4, 1/2}
        detail["dors"][str(r)] = {}
        for t in TS:
            K = shoup_k(t)
            blind_opt = exact_opt_from_masks(dists["uniform"], masks_a[t])
            prev_opt_a = None
            prev_opt_b = None
            prev_dors_mass = None
            detail["dors"][str(r)][str(t)] = {}
            for eps in EPS_LIST:
                row0 = [Fraction(1 - eps, r) if (x % 2 == 0) else Fraction(eps, r) for x in range(r)]
                row1 = [Fraction(1 - eps, r) if (x % 2 == 1) else Fraction(eps, r) for x in range(r)]
                assert sum(row0, Fraction(0)) + sum(row1, Fraction(0)) == 1
                opt_a = exact_opt_from_masks(row0, masks_a[t]) + exact_opt_from_masks(row1, masks_a[t])
                opt_b = exact_opt_from_masks(row0, masks_b[t]) + exact_opt_from_masks(row1, masks_b[t])
                topk_total = top_k_mass(row0, K) + top_k_mass(row1, K)
                dors_mass = max(row0) + max(row1)  # exact 2*(1-eps)/r
                assert dors_mass == Fraction(2) * (1 - eps) / r
                dors_bnd = min(Fraction(1), Fraction(K) * dors_mass)

                assert opt_a <= opt_b <= topk_total <= dors_bnd
                assert opt_a >= blind_opt
                if eps == Fraction(1, 2):
                    assert opt_a == blind_opt and opt_b == blind_opt
                if opt_b > opt_a:
                    model_b_dors_diffs += 1
                    # Exact theoretical formula: occurs iff T == 1 and r == 1 (mod 4) and eps < 1/2
                    assert t == 1 and r % 4 == 1 and eps < Fraction(1, 2)
                    assert opt_b - opt_a == Fraction(1 - 2 * eps, r)
                    detail["model_b_dors_diffs"].append({
                        "r": r, "T": t, "eps": str(eps),
                        "opt_a": str(opt_a), "opt_b": str(opt_b), "diff": str(opt_b - opt_a)
                    })
                if prev_opt_a is not None:
                    if opt_a > prev_opt_a or opt_b > prev_opt_b or dors_mass > prev_dors_mass:
                        dors_monotone_all = False
                prev_opt_a = opt_a
                prev_opt_b = opt_b
                prev_dors_mass = dors_mass
                dors_cells_checked += 1

                ek = str(eps)
                rec_d = {
                    "opt_a": str(opt_a),
                    "opt_b": str(opt_b),
                    "opt_a_f": round(float(opt_a), 6),
                    "opt_b_f": round(float(opt_b), 6),
                    "blind": str(blind_opt),
                    "gain_a": str(opt_a - blind_opt),
                    "gain_a_f": round(float(opt_a - blind_opt), 6),
                    "topk": str(topk_total),
                    "topk_f": round(float(topk_total), 6),
                    "gap_a_f": round(float(topk_total - opt_a), 6),
                    "dors_mass": str(dors_mass),
                    "dors_bnd_f": round(float(dors_bnd), 6),
                }
                detail["dors"][str(r)][str(t)][ek] = rec_d
                if r == 19 and t in (1, 2, 4):
                    dors_r19.setdefault(f"T{t}", {})[ek] = [
                        rec_d["opt_a_f"], rec_d["gain_a_f"], rec_d["topk_f"], rec_d["dors_bnd_f"]
                    ]

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2384",
        "primes": list(PRIMES),
        "budgets": list(TS),
        "single_cells_checked": single_cells_checked,
        "dors_cells_checked": dors_cells_checked,
        "adapt_nonadapt_single_checks": adapt_nonadapt_single_checks,
        "adapt_nonadapt_dors_checks": adapt_nonadapt_dors_checks,
        "adapt_equals_nonadapt_all": True,
        "all_t2380_bounds_verified": all_bounds_hold,
        "dors_monotone_in_eps_all": dors_monotone_all,
        "model_b_max_roots_match": model_b_max_roots_match,
        "model_b_single_equals_a": model_b_single_equals_a,
        "model_b_dors_strict_diffs": model_b_dors_diffs,
        "max_roots_by_r": max_roots_by_r,
        "shoup_roots": [(t + 2) * (t + 1) // 2 for t in TS],
        "strict_gap_cells": strict_gap_cells,
        "gap_summary": gap_summary,
        "r19_single_opt_topk_gap_r2": headline_r19,
        "r19_dors_opt_gain_topk_bnd": dors_r19,
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    if verbose:
        return out, detail
    js = json.dumps(out, sort_keys=True)
    assert len(js) < 6000, f"JSON too large: {len(js)} bytes"
    print(js)
    return out


if __name__ == "__main__":
    if "--dump-detail" in sys.argv:
        out, detail = run_all(verbose=True)
        with open("detail_t2384.json", "w", encoding="utf-8") as f:
            json.dump({"summary": out, "detail": detail}, f, indent=2)
        print(f"Dumped detail_t2384.json in {out['elapsed_s']} s; json_bytes={len(json.dumps(out, sort_keys=True))}")
    else:
        run_all(verbose=False)
