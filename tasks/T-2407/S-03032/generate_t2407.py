#!/usr/bin/env python3
"""Producer for T-2407: Non-uniform composite-order adaptive GGM separation and policy witnesses.

Pure Python stdlib, exact rational (fractions.Fraction) arithmetic throughout.
Generates lossless packed results + independently replayable optimal adaptive policy trees
for every strict-gain cell across N in {6,8,9,10,12,16,20}, Models A and B, 5 exact priors,
and query budgets T in {0..5} (420 exact cells).
"""
import base64
import hashlib
import json
import lzma
import math
import time
from fractions import Fraction
from pathlib import Path

ORDERS = (6, 8, 9, 10, 12, 16, 20)
MODELS = ("A", "B")
PRIORS = ("uniform", "heavy_atom_0", "heavy_atom_half", "zipf", "geometric")
T_MAX = 5


def lcm_upto(n: int) -> int:
    res = 1
    for i in range(1, n + 1):
        res = res * i // math.gcd(res, i)
    return res


def prime_divisors(n: int):
    ps = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            ps.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        ps.append(x)
    return ps


def prior_weights(n: int, name: str):
    """Exact positive integer weights; exact Fraction probability is w[x] / sum(w)."""
    if name == "uniform":
        return [1] * n
    if name == "heavy_atom_0":
        w = [1] * n
        w[0] = n - 1
        return w
    if name == "heavy_atom_half":
        w = [1] * n
        w[n // 2] = n - 1
        return w
    if name == "zipf":
        L = lcm_upto(n)
        return [L // (x + 1) for x in range(n)]
    if name == "geometric":
        # Exact (2/3)^x weights: 3^(n-1-x) * 2^x
        return [(3 ** (n - 1 - x)) * (2 ** x) for x in range(n)]
    raise ValueError(f"Unknown prior: {name}")


def shoup_k(t: int) -> int:
    return 1 + (t + 2) * (t + 1) // 2


def build_dag(n: int, t_max: int, model_b: bool):
    """Build exact reachable form-set DAG from F_0 = {(1,0), (0,1)} up to depth t_max."""
    eval_tbl = tuple(
        tuple((a + b * x) % n for x in range(n))
        for a in range(n)
        for b in range(n)
    )
    init = tuple(sorted((1 * n + 0, 0 * n + 1)))
    id_of = {init: 0}
    layers = [[0]]
    all_F = [init]
    edges = [[]]

    for t in range(1, t_max + 1):
        nxt_ids = []
        for fid in layers[t - 1]:
            F = all_F[fid]
            Fset = set(F)
            k = len(F)
            cands = set()
            for i in range(k):
                ai, bi = divmod(F[i], n)
                if model_b:
                    nf = ((-ai) % n) * n + ((-bi) % n)
                    if nf not in Fset:
                        cands.add(nf)
                for j in range(i, k):
                    aj, bj = divmod(F[j], n)
                    nf1 = ((ai + aj) % n) * n + ((bi + bj) % n)
                    if nf1 not in Fset:
                        cands.add(nf1)
                    nf2 = ((ai - aj) % n) * n + ((bi - bj) % n)
                    if nf2 not in Fset:
                        cands.add(nf2)
                    if i != j:
                        nf3 = ((aj - ai) % n) * n + ((bj - bi) % n)
                        if nf3 not in Fset:
                            cands.add(nf3)
            elist = []
            for nf in sorted(cands):
                nF = tuple(sorted(F + (nf,)))
                nfid = id_of.get(nF)
                if nfid is None:
                    nfid = len(all_F)
                    id_of[nF] = nfid
                    all_F.append(nF)
                    edges.append([])
                    nxt_ids.append(nfid)
                elist.append((nf, nfid))
            edges[fid] = elist
        layers.append(nxt_ids)

    return all_F, layers, edges, eval_tbl


def obs_partition(n: int, F, eval_tbl):
    """Exact observation equivalence partition of ZMod n induced by pairwise equalities on F."""
    ev_F = [eval_tbl[f] for f in F]
    groups = {}
    for x in range(n):
        first = {}
        sig = []
        for i, ef in enumerate(ev_F):
            v = ef[x]
            p = first.get(v)
            if p is None:
                first[v] = i
                sig.append(i)
            else:
                sig.append(p)
        tsig = tuple(sig)
        groups[tsig] = groups.get(tsig, 0) | (1 << x)
    return tuple(groups.values())


def naive_root_mask_score(n: int, F, eval_tbl, w):
    """Buggy prime-order root-mask scoring: counts every colliding secret individually + 1 default guess."""
    ev_F = [eval_tbl[f] for f in F]
    k = len(ev_F)
    coll_score = 0
    non_coll_max = 0
    for x in range(n):
        seen = set()
        hit = False
        for ef in ev_F:
            v = ef[x]
            if v in seen:
                hit = True
                break
            seen.add(v)
        if hit:
            coll_score += w[x]
        else:
            if w[x] > non_coll_max:
                non_coll_max = w[x]
    return coll_score + non_coll_max


def compute_bounds(n: int, w, t: int):
    """Compute exact global top-K, per-prime-coset top-K, and per-prime-coset min-entropy bounds."""
    K = shoup_k(t)
    w_tot = sum(w)
    global_topk = Fraction(sum(sorted(w, reverse=True)[:K]), w_tot)
    coset_topk_by_p = {}
    coset_me_by_p = {}
    for p in prime_divisors(n):
        m = n // p
        topk_num = 0
        me_num = 0
        for c in range(m):
            fiber_w = [w[(c + m * y) % n] for y in range(p)]
            topk_num += sum(sorted(fiber_w, reverse=True)[:K])
            me_num += max(fiber_w)
        coset_topk_by_p[str(p)] = Fraction(topk_num, w_tot)
        coset_me_by_p[str(p)] = min(Fraction(1), Fraction(K * me_num, w_tot))
    return global_topk, coset_topk_by_p, coset_me_by_p


def replay_policy_tree(n: int, model_b: bool, tree: dict, w, t_budget: int) -> int:
    """Completely independent, zero-DP-trust replayer of an adaptive policy tree.

    For every x in ZMod n, starts at F_0 = [(1,0), (0,1)], branches ONLY on observable
    collision signatures (zero peeking at x), verifies every queried form is a legal
    1-step Model A/B operation from previously held forms, verifies depth <= t_budget,
    and returns exact integer weight sum of correctly guessed secrets.
    """
    init_forms = [(1 % n, 0), (0, 1 % n)]

    def is_legal_step(forms, nf):
        fset = set(forms)
        if nf in fset:
            return False
        k = len(forms)
        for i in range(k):
            ai, bi = forms[i]
            if model_b and ((-ai) % n, (-bi) % n) == nf:
                return True
            for j in range(i, k):
                aj, bj = forms[j]
                if ((ai + aj) % n, (bi + bj) % n) == nf:
                    return True
                if ((ai - aj) % n, (bi - bj) % n) == nf:
                    return True
                if ((aj - ai) % n, (bj - bi) % n) == nf:
                    return True
        return False

    def eval_f(f, x):
        return (f[0] + f[1] * x) % n

    def trace_node(node, forms, x, depth):
        if "g" in node:
            assert depth <= t_budget
            return node["g"]
        assert depth < t_budget, "Policy exceeds budget T"
        nf = (node["f"][0], node["f"][1])
        assert is_legal_step(forms, nf), f"Illegal step {nf} from {forms}"
        v_new = eval_f(nf, x)
        # Signature: bitmask of indices in `forms` colliding with `nf` at x
        sig = 0
        for idx, f in enumerate(forms):
            if eval_f(f, x) == v_new:
                sig |= (1 << idx)
        # Canonical sorted form order matching sorted tuple in DAG
        next_forms = sorted(forms + [nf])
        child = node["b"][str(sig)]
        return trace_node(child, next_forms, x, depth + 1)

    # Root splits on initial observation P == Q (i.e. x == 1 mod n)
    hit_tree = tree["hit"]
    miss_tree = tree["miss"]
    init_sorted = sorted(init_forms)
    total = 0
    for x in range(n):
        p_eq_q = (eval_f(init_sorted[0], x) == eval_f(init_sorted[1], x))
        guess = trace_node(hit_tree if p_eq_q else miss_tree, init_sorted, x, 0)
        assert 0 <= guess < n
        if guess == x:
            total += w[x]
    return total


def solve_all():
    t0 = time.monotonic()
    cells = []
    policies = {}
    overcount_witnesses = []
    dag_stats = {}

    for n in ORDERS:
        w_map = {pname: prior_weights(n, pname) for pname in PRIORS}
        for model in MODELS:
            model_b = (model == "B")
            all_F, layers, edges, eval_tbl = build_dag(n, T_MAX, model_b)
            dag_stats[f"{n}:{model}"] = [len(lay) for lay in layers]
            parts = [obs_partition(n, F, eval_tbl) for F in all_F]
            ev_by_fid = [tuple(eval_tbl[f] for f in F) for F in all_F]

            # Record concrete multi-root overcounting example under uniform prior at T=1..3
            w_unif = w_map["uniform"]
            best_oc = None
            for t in (1, 2, 3):
                for fid in layers[t]:
                    true_s = len(parts[fid])  # for uniform w=1, each class contributes 1
                    naive_s = naive_root_mask_score(n, all_F[fid], eval_tbl, w_unif)
                    if naive_s > true_s:
                        cand = (naive_s - true_s, -t, naive_s, true_s, fid)
                        if best_oc is None or cand > best_oc:
                            best_oc = cand
            if best_oc is not None:
                diff, neg_t, naive_s, true_s, fid = best_oc
                forms_list = [[f // n, f % n] for f in all_F[fid]]
                # Show actual classes for the witness
                cls_list = []
                for cm in parts[fid]:
                    xs = [x for x in range(n) if (cm >> x) & 1]
                    cls_list.append(xs)
                overcount_witnesses.append({
                    "N": n, "model": model, "T": -neg_t,
                    "forms": forms_list,
                    "true_obs_classes": len(cls_list),
                    "naive_root_mask_count": naive_s,
                    "overcount_num": diff,
                    "overcount_frac": str(Fraction(diff, n)),
                    "classes": cls_list,
                })

            # Shared split cache across all 5 priors for this (N, model)
            split_cache = {}
            def get_split(fid, nf, mask):
                key = (fid, nf, mask)
                res = split_cache.get(key)
                if res is not None:
                    return res
                ev_nf = eval_tbl[nf]
                ev_F = ev_by_fid[fid]
                groups = {}
                m = mask
                while m:
                    lsb = m & -m
                    x = lsb.bit_length() - 1
                    m -= lsb
                    v = ev_nf[x]
                    sig = 0
                    for idx, ef in enumerate(ev_F):
                        if ef[x] == v:
                            sig |= (1 << idx)
                    groups[sig] = groups.get(sig, 0) | lsb
                # Store as tuple of (sig, submask) sorted by sig for deterministic policy replay
                res = tuple(sorted(groups.items()))
                split_cache[key] = res
                return res

            # Initial observation partition of F_0 = sorted([(1,0), (0,1)])
            init_hit_mask = 1 << (1 % n)
            init_miss_mask = ((1 << n) - 1) ^ init_hit_mask
            assert set(parts[0]) == {init_hit_mask, init_miss_mask}

            for pname in PRIORS:
                w = w_map[pname]
                w_tot = sum(w)

                max_cache = {}
                def mask_argmax(mask):
                    res = max_cache.get(mask)
                    if res is not None:
                        return res
                    best_w = -1
                    best_x = 0
                    m = mask
                    while m:
                        lsb = m & -m
                        x = lsb.bit_length() - 1
                        m -= lsb
                        if w[x] > best_w:
                            best_w = w[x]
                            best_x = x
                    res = (best_w, best_x)
                    max_cache[mask] = res
                    return res

                # Non-adaptive BFS optima + best form set witness
                nonadap_num = []
                nonadap_fid = []
                for t in range(T_MAX + 1):
                    best_val = -1
                    best_fid = layers[t][0]
                    for fid in layers[t]:
                        val = sum(mask_argmax(cm)[0] for cm in parts[fid])
                        if val > best_val:
                            best_val = val
                            best_fid = fid
                    nonadap_num.append(best_val)
                    nonadap_fid.append(best_fid)

                # Full adaptive observation-partition DP (zero non-general pruning!)
                memo = {}
                choice = {}

                def dp(fid, mask, rem):
                    if (mask & (mask - 1)) == 0 or rem == 0:
                        return mask_argmax(mask)[0]
                    key = (fid, mask, rem)
                    res = memo.get(key)
                    if res is not None:
                        return res
                    best = mask_argmax(mask)[0]
                    best_act = None
                    if rem == 1:
                        for nf, nfid in edges[fid]:
                            subs = get_split(fid, nf, mask)
                            if len(subs) == 1:
                                continue
                            val = sum(mask_argmax(sm)[0] for _, sm in subs)
                            if val > best:
                                best = val
                                best_act = (nf, nfid)
                    else:
                        for nf, nfid in edges[fid]:
                            subs = get_split(fid, nf, mask)
                            val = sum(dp(nfid, sm, rem - 1) for _, sm in subs)
                            if val > best:
                                best = val
                                best_act = (nf, nfid)
                    memo[key] = best
                    choice[key] = best_act
                    return best

                def extract_tree(fid, mask, rem):
                    if (mask & (mask - 1)) == 0 or rem == 0:
                        return {"g": mask_argmax(mask)[1]}
                    act = choice.get((fid, mask, rem))
                    if act is None:
                        return {"g": mask_argmax(mask)[1]}
                    nf, nfid = act
                    subs = get_split(fid, nf, mask)
                    branches = {
                        str(sig): extract_tree(nfid, sm, rem - 1)
                        for sig, sm in subs
                    }
                    return {"f": [nf // n, nf % n], "b": branches}

                for t in range(T_MAX + 1):
                    ad_hit = dp(0, init_hit_mask, t)
                    ad_miss = dp(0, init_miss_mask, t)
                    ad_num = ad_hit + ad_miss
                    na_num = nonadap_num[t]
                    assert ad_num >= na_num

                    na_frac = Fraction(na_num, w_tot)
                    ad_frac = Fraction(ad_num, w_tot)
                    gain_frac = ad_frac - na_frac
                    global_topk, coset_topk, coset_me = compute_bounds(n, w, t)

                    assert ad_frac <= global_topk, f"Global top-K violated on {n} {model} {pname} T={t}"
                    for p_str, ct in coset_topk.items():
                        assert ad_frac <= ct, f"Coset top-K violated on {n} {model} {pname} T={t} p={p_str}"
                    for p_str, cm_b in coset_me.items():
                        assert ad_frac <= cm_b, f"Coset ME violated on {n} {model} {pname} T={t} p={p_str}"

                    cell_key = f"{n}:{model}:{pname}:{t}"
                    if ad_num > na_num:
                        tree = {
                            "hit": extract_tree(0, init_hit_mask, t),
                            "miss": extract_tree(0, init_miss_mask, t),
                        }
                        replayed = replay_policy_tree(n, model_b, tree, w, t)
                        assert replayed == ad_num, f"Replay mismatch on {cell_key}: {replayed} != {ad_num}"
                        policies[cell_key] = tree

                    cells.append({
                        "N": n,
                        "model": model,
                        "prior": pname,
                        "T": t,
                        "w_tot": w_tot,
                        "nonadapt_num": na_num,
                        "adapt_num": ad_num,
                        "nonadapt": str(na_frac),
                        "adapt": str(ad_frac),
                        "gain": str(gain_frac),
                        "strict_gain": ad_num > na_num,
                        "global_topk": str(global_topk),
                        "coset_topk_min": str(min(coset_topk.values())),
                        "coset_me_min": str(min(coset_me.values())),
                        "nonadapt_forms": [[f // n, f % n] for f in all_F[nonadap_fid[t]]],
                    })

    dt = time.monotonic() - t0
    strict_cells = [c for c in cells if c["strict_gain"]]
    print(f"Computed {len(cells)} cells in {dt:.2f}s | strict_gain_cells={len(strict_cells)} | policies={len(policies)} | overcount_witnesses={len(overcount_witnesses)}")
    return {
        "schema": "t2407-data-v1",
        "orders": list(ORDERS),
        "models": list(MODELS),
        "priors": list(PRIORS),
        "t_max": T_MAX,
        "dag_stats": dag_stats,
        "cells": cells,
        "policies": policies,
        "overcount_witnesses": overcount_witnesses,
    }


def main():
    root = Path(__file__).resolve().parent
    data = solve_all()
    raw = json.dumps(data, separators=(",", ":"), sort_keys=True).encode("utf-8")
    packed = base64.b85encode(lzma.compress(raw, preset=9)).decode("ascii")
    out_path = root / "data_t2407.lzma.b85"
    out_path.write_text(packed, encoding="utf-8")
    print(f"Wrote {out_path.name}: raw={len(raw)} B, packed={len(packed)} B, sha256={hashlib.sha256(packed.encode()).hexdigest()}")

    # Print full breakdown of strict-gain cells for analysis
    strict = [c for c in data["cells"] if c["strict_gain"]]
    by_model = {m: sum(1 for c in strict if c["model"] == m) for m in MODELS}
    by_prior = {p: sum(1 for c in strict if c["prior"] == p) for p in PRIORS}
    by_N = {n: sum(1 for c in strict if c["N"] == n) for n in ORDERS}
    by_T = {t: sum(1 for c in strict if c["T"] == t) for t in range(T_MAX + 1)}
    print("Strict by model:", by_model)
    print("Strict by prior:", by_prior)
    print("Strict by N:", by_N)
    print("Strict by T:", by_T)
    # Find non-uniform-only strict gains (where uniform has NO gain at same N, model, T)
    unif_strict = {(c["N"], c["model"], c["T"]) for c in strict if c["prior"] == "uniform"}
    nonunif_only = [c for c in strict if c["prior"] != "uniform" and (c["N"], c["model"], c["T"]) not in unif_strict]
    print("Non-uniform-ONLY strict gains (uniform gain = 0):", len(nonunif_only))
    for c in nonunif_only:
        print(f"  N={c['N']} M={c['model']} T={c['T']} {c['prior']}: na={c['nonadapt']} ad={c['adapt']} gain={c['gain']}")
    # Find uniform-strict suppressed by non-uniform
    cell_map = {(c["N"], c["model"], c["prior"], c["T"]): c for c in data["cells"]}
    suppressed = []
    for (n, m, t) in sorted(unif_strict):
        for p in PRIORS:
            if p != "uniform" and not cell_map[(n, m, p, t)]["strict_gain"]:
                suppressed.append((n, m, t, p))
    print("Uniform-strict SUPPRESSED by non-uniform prior:", len(suppressed), suppressed)


if __name__ == "__main__":
    main()
