#!/usr/bin/env python3
"""Standalone pure-stdlib verifier for T-2407.

Independently recomputes all 420 exact rational cells (N in {6,8,9,10,12,16,20},
Models A & B, 5 exact priors, T in {0..5}) via exhaustive non-adaptive BFS and
full adaptive observation-partition DP, independently replays all 66 strict-gain
policy trees with zero trust in the DP, runs a no-memo brute-force game-tree
cross-check on N=6 (T=0..2, 30 cells), verifies global top-K and per-prime-coset
top-K/min-entropy bounds on every cell, and checks all 14 multi-root overcounting
witnesses. Emits compact deterministic JSON (< 6 KB) in < 120 s.
"""
import base64
import json
import lzma
import math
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
        return [(3 ** (n - 1 - x)) * (2 ** x) for x in range(n)]
    raise ValueError(f"Unknown prior: {name}")


def shoup_k(t: int) -> int:
    return 1 + (t + 2) * (t + 1) // 2


def build_dag(n: int, t_max: int, model_b: bool):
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
    ev_F = [eval_tbl[f] for f in F]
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
    """Zero-DP-trust standalone policy tree replayer."""
    init_sorted = sorted([(1 % n, 0), (0, 1 % n)])

    def is_legal_step(forms, nf):
        if nf in set(forms):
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
        assert depth < t_budget
        nf = (node["f"][0], node["f"][1])
        assert is_legal_step(forms, nf)
        v_new = eval_f(nf, x)
        sig = 0
        for idx, f in enumerate(forms):
            if eval_f(f, x) == v_new:
                sig |= (1 << idx)
        next_forms = sorted(forms + [nf])
        return trace_node(node["b"][str(sig)], next_forms, x, depth + 1)

    total = 0
    for x in range(n):
        p_eq_q = (eval_f(init_sorted[0], x) == eval_f(init_sorted[1], x))
        guess = trace_node(tree["hit"] if p_eq_q else tree["miss"], init_sorted, x, 0)
        assert 0 <= guess < n
        if guess == x:
            total += w[x]
    return total


def bruteforce_adaptive_small(n: int, model_b: bool, w, t_budget: int) -> int:
    """No-memo, no-DAG, no-pruning exhaustive game-tree check for small (N=6, T<=2)."""
    def eval_f(f, x):
        return (f[0] + f[1] * x) % n

    def step_forms(forms):
        fset = set(forms)
        out = set()
        k = len(forms)
        for i in range(k):
            ai, bi = forms[i]
            if model_b:
                nf = ((-ai) % n, (-bi) % n)
                if nf not in fset:
                    out.add(nf)
            for j in range(i, k):
                aj, bj = forms[j]
                for nf in (((ai + aj) % n, (bi + bj) % n),
                           ((ai - aj) % n, (bi - bj) % n),
                           ((aj - ai) % n, (bj - bi) % n)):
                    if nf not in fset:
                        out.add(nf)
        return out

    def rec(forms, cands, rem):
        if len(cands) <= 1 or rem == 0:
            return max((w[x] for x in cands), default=0)
        best = max(w[x] for x in cands)
        for nf in step_forms(forms):
            groups = {}
            for x in cands:
                v = eval_f(nf, x)
                sig = tuple(i for i, f in enumerate(forms) if eval_f(f, x) == v)
                groups.setdefault(sig, []).append(x)
            next_forms = forms + (nf,)
            val = sum(rec(next_forms, sub, rem - 1) for sub in groups.values())
            if val > best:
                best = val
        return best

    init = ((1 % n, 0), (0, 1 % n))
    hit = [x for x in range(n) if eval_f(init[0], x) == eval_f(init[1], x)]
    miss = [x for x in range(n) if eval_f(init[0], x) != eval_f(init[1], x)]
    return rec(init, hit, t_budget) + rec(init, miss, t_budget)


def main():
    root = Path(__file__).resolve().parent
    packed_text = (root / "data_t2407.lzma.b85").read_text(encoding="utf-8")
    pub = json.loads(lzma.decompress(base64.b85decode(packed_text)).decode("utf-8"))
    pub_cells = {(c["N"], c["model"], c["prior"], c["T"]): c for c in pub["cells"]}
    pub_policies = pub["policies"]
    pub_overcounts = pub["overcount_witnesses"]
    assert len(pub_cells) == 420

    cells_checked = 0
    strict_cells = 0
    policies_replayed = 0
    global_topk_ok = 0
    coset_topk_ok = 0
    coset_me_ok = 0
    prime_coset_checks = 0
    bruteforce_checks = 0
    strict_by_model = {"A": 0, "B": 0}
    strict_by_prior = {p: 0 for p in PRIORS}
    strict_by_N = {str(n): 0 for n in ORDERS}
    strict_by_T = {str(t): 0 for t in range(T_MAX + 1)}
    max_gain_frac = Fraction(0)
    max_gain_cell = None
    unif_strict_keys = set()
    nonunif_strict_list = []

    for n in ORDERS:
        w_map = {pname: prior_weights(n, pname) for pname in PRIORS}
        for model in MODELS:
            model_b = (model == "B")
            all_F, layers, edges, eval_tbl = build_dag(n, T_MAX, model_b)
            assert pub["dag_stats"][f"{n}:{model}"] == [len(lay) for lay in layers]
            parts = [obs_partition(n, F, eval_tbl) for F in all_F]
            ev_by_fid = [tuple(eval_tbl[f] for f in F) for F in all_F]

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
                res = tuple(sorted(groups.items()))
                split_cache[key] = res
                return res

            init_hit = 1 << (1 % n)
            init_miss = ((1 << n) - 1) ^ init_hit

            for pname in PRIORS:
                w = w_map[pname]
                w_tot = sum(w)

                max_cache = {}
                def mask_max(mask):
                    v = max_cache.get(mask)
                    if v is not None:
                        return v
                    best = 0
                    m = mask
                    while m:
                        lsb = m & -m
                        x = lsb.bit_length() - 1
                        m -= lsb
                        if w[x] > best:
                            best = w[x]
                    max_cache[mask] = best
                    return best

                nonadap_num = []
                for t in range(T_MAX + 1):
                    best_val = 0
                    for fid in layers[t]:
                        val = sum(mask_max(cm) for cm in parts[fid])
                        if val > best_val:
                            best_val = val
                    nonadap_num.append(best_val)

                memo = {}
                def dp(fid, mask, rem):
                    if (mask & (mask - 1)) == 0 or rem == 0:
                        return mask_max(mask)
                    key = (fid, mask, rem)
                    res = memo.get(key)
                    if res is not None:
                        return res
                    best = mask_max(mask)
                    if rem == 1:
                        for nf, _ in edges[fid]:
                            subs = get_split(fid, nf, mask)
                            if len(subs) == 1:
                                continue
                            val = sum(mask_max(sm) for _, sm in subs)
                            if val > best:
                                best = val
                    else:
                        for nf, nfid in edges[fid]:
                            subs = get_split(fid, nf, mask)
                            val = sum(dp(nfid, sm, rem - 1) for _, sm in subs)
                            if val > best:
                                best = val
                    memo[key] = best
                    return best

                for t in range(T_MAX + 1):
                    ad_num = dp(0, init_hit, t) + dp(0, init_miss, t)
                    na_num = nonadap_num[t]
                    assert ad_num >= na_num

                    # Brute-force independent check on N=6, T<=2
                    if n == 6 and t <= 2:
                        bf = bruteforce_adaptive_small(n, model_b, w, t)
                        assert bf == ad_num, f"Brute-force mismatch N=6 {model} {pname} T={t}"
                        bruteforce_checks += 1

                    na_frac = Fraction(na_num, w_tot)
                    ad_frac = Fraction(ad_num, w_tot)
                    gain_frac = ad_frac - na_frac
                    global_topk, coset_topk, coset_me = compute_bounds(n, w, t)

                    assert ad_frac <= global_topk
                    global_topk_ok += 1
                    all_ct = all(ad_frac <= v for v in coset_topk.values())
                    all_cm = all(ad_frac <= v for v in coset_me.values())
                    assert all_ct and all_cm
                    coset_topk_ok += 1
                    coset_me_ok += 1
                    prime_coset_checks += len(coset_topk)

                    pc = pub_cells[(n, model, pname, t)]
                    assert pc["w_tot"] == w_tot
                    assert pc["nonadapt_num"] == na_num
                    assert pc["adapt_num"] == ad_num
                    assert pc["nonadapt"] == str(na_frac)
                    assert pc["adapt"] == str(ad_frac)
                    assert pc["gain"] == str(gain_frac)
                    assert pc["strict_gain"] == (ad_num > na_num)
                    assert pc["global_topk"] == str(global_topk)
                    assert pc["coset_topk_min"] == str(min(coset_topk.values()))
                    assert pc["coset_me_min"] == str(min(coset_me.values()))

                    # Verify non-adaptive witness form set actually achieves na_num
                    na_forms = tuple(f[0] * n + f[1] for f in pc["nonadapt_forms"])
                    assert len(na_forms) == 2 + t
                    na_part = obs_partition(n, na_forms, eval_tbl)
                    assert sum(mask_max(cm) for cm in na_part) == na_num

                    cell_key = f"{n}:{model}:{pname}:{t}"
                    if ad_num > na_num:
                        strict_cells += 1
                        strict_by_model[model] += 1
                        strict_by_prior[pname] += 1
                        strict_by_N[str(n)] += 1
                        strict_by_T[str(t)] += 1
                        if pname == "uniform":
                            unif_strict_keys.add((n, model, t))
                        else:
                            nonunif_strict_list.append((n, model, pname, t, str(gain_frac)))
                        if gain_frac > max_gain_frac:
                            max_gain_frac = gain_frac
                            max_gain_cell = cell_key
                        assert cell_key in pub_policies, f"Missing policy for {cell_key}"
                        replayed = replay_policy_tree(n, model_b, pub_policies[cell_key], w, t)
                        assert replayed == ad_num, f"Policy replay failed for {cell_key}"
                        policies_replayed += 1
                    else:
                        assert cell_key not in pub_policies

                    cells_checked += 1

    assert policies_replayed == strict_cells == len(pub_policies)

    # Verify all 14 multi-root overcounting witnesses independently
    overcounts_verified = 0
    for ow in pub_overcounts:
        n = ow["N"]
        eval_tbl = tuple(tuple((a + b * x) % n for x in range(n)) for a in range(n) for b in range(n))
        forms = tuple(f[0] * n + f[1] for f in ow["forms"])
        parts = obs_partition(n, forms, eval_tbl)
        naive_s = naive_root_mask_score(n, forms, eval_tbl, [1] * n)
        true_s = len(parts)
        assert naive_s == ow["naive_root_mask_count"]
        assert true_s == ow["true_obs_classes"]
        assert naive_s - true_s == ow["overcount_num"] > 0
        overcounts_verified += 1

    nonunif_only = [
        f"{n}:{m}:{p}:{t}:{g}"
        for (n, m, p, t, g) in nonunif_strict_list
        if (n, m, t) not in unif_strict_keys
    ]
    suppressed_by_nonunif = []
    for (n, m, t) in sorted(unif_strict_keys):
        for p in PRIORS:
            if p != "uniform" and not pub_cells[(n, m, p, t)]["strict_gain"]:
                suppressed_by_nonunif.append(f"{n}:{m}:{p}:{t}")

    out = {
        "ok": True,
        "cells_checked": cells_checked,
        "strict_gain_cells": strict_cells,
        "policies_replayed": policies_replayed,
        "bruteforce_n6_checks": bruteforce_checks,
        "global_topk_bounds_ok": global_topk_ok,
        "coset_topk_bounds_ok": coset_topk_ok,
        "coset_min_entropy_bounds_ok": coset_me_ok,
        "prime_coset_bound_checks": prime_coset_checks,
        "overcount_witnesses_verified": overcounts_verified,
        "strict_by_model": strict_by_model,
        "strict_by_prior": strict_by_prior,
        "strict_by_N": strict_by_N,
        "strict_by_T": strict_by_T,
        "max_gain_cell": max_gain_cell,
        "max_gain_frac": str(max_gain_frac),
        "nonuniform_only_strict_gains": nonunif_only,
        "uniform_strict_suppressed_count": len(suppressed_by_nonunif),
        "odd_composite_n9_strict_gains": strict_by_N["9"],
        "all_exact_rational": True,
        "no_wall_clock_or_asymptotic_speedup_claim": True,
    }
    text = json.dumps(out, sort_keys=True)
    assert len(text) < 6000, f"JSON too large: {len(text)} B"
    print(text)


if __name__ == "__main__":
    main()
