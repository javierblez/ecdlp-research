#!/usr/bin/env python3
"""T-2190 stdlib verifier: control-prime atlas block A in [101,120], p in [201,2000],
and the global A<=120 split-witness test.

Reads shipped artifacts and recomputes from scratch:
  * fresh root-GCD criterion scan of A in [101,120] x 257 primes = 5,140 cells;
    116 exception cells, 96 exception primes, 161 clean controls, all 20 per-order
    sets, bitrows and clean list;
  * factor degrees {1:76,2:35,3:3,4:1,6:1}, 76 split cells, 40 non-split cells
    (max d=6 at (112,257)), Rabin certification of all 37 non-split (p,d) moduli;
  * all 116 exception cells: certified field, explicit primitive A-th root, |mu_A|=A,
    closure/inverses, (-1 in mu_A) iff 2|A, c2, close2/close3 census, 112 universal
    pairs in the 56 cells with 3|A, 1,680 extra pairs, direct F_p gcd degrees
    {1:1119,2:474,3:30,4:45,6:12}, max 6, Frobenius closure 116/116;
  * local split-witness tables for all 96 block exception primes in [101,120]
    (72 holds/89 cells; 24 failure primes/27 cells);
  * fresh global criterion scan A in [2,120] x 257 primes = 30,583 cells (444
    exception cells, 166 exception primes), global split-witness table for all 96
    block primes, and counterexamples to the refined A<=120 structural hypothesis:
    1181 (block, only order 120, d=2) and 263 (global, only order 91, d=3);
  * verdict flags and shipped results JSON equality.

Stdlib only, deterministic, no peer code executed.  Last stdout line:
ECDLP_RESULT_JSON: {...} (<6 KB) matching reproduce.expected.
"""
import hashlib, json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E
from preds_t2190 import (PRED_SETS, PRED_NONSPLIT, PRED_D_HIST, PRED_CELLS, PRED_EXCEPTION_CELLS,
                         PRED_EXCEPTION_PRIMES, PRED_CLEAN_PRIMES, PRED_EXCEPTION_ORDERS,
                         PRED_SPLIT_CELLS, PRED_NONSPLIT_CELLS, PRED_LOCAL_NO_SPLIT_PRIMES,
                         PRED_LOCAL_NO_SPLIT_CELLS, PRED_GLOBAL_BLOCK_NO_SPLIT_PRIMES,
                         PRED_ALL_A120_NO_SPLIT_PRIMES, PRED_ALL_A120_EXC_PRIMES, PRED_ALL_A120_EXC_CELLS)

A_MIN, A_MAX = 101, 120
BLOCK_ORDERS = list(range(A_MIN, A_MAX + 1))
ALL_ORDERS = list(range(2, A_MAX + 1))
P_LO, P_HI = 201, 2000


def build_phis(N):
    phis = {1: [-1, 1]}

    def poly_div_exact(a, b):
        a = list(a); db = len(b) - 1; assert b[-1] == 1
        q = [0] * (len(a) - len(b) + 1)
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            sh = len(a) - 1 - db; c = a[-1]; q[sh] = c
            if c:
                for k in range(db + 1): a[sh + k] -= c * b[k]
            while len(a) > 1 and a[-1] == 0: a.pop()
        assert len(a) == 1 and a[0] == 0
        while len(q) > 1 and q[-1] == 0: q.pop()
        return q

    for n in range(2, N + 1):
        p = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0: p = poly_div_exact(p, phis[d])
        phis[n] = p
    return phis


PHIS = build_phis(A_MAX)
for A in ALL_ORDERS:
    E.PHI[A] = PHIS[A]
COMB = {A: [math.comb(A, k) for k in range(A + 1)] for A in ALL_ORDERS}


def is_exception(A, p):
    assert A % p != 0
    g = [c % p for c in COMB[A]]
    c = 1 if A % 2 == 0 else p - 1
    g[0] = (g[0] - c) % p
    g = E.ptrim(g, p)
    r = [0] * (A + 1); r[0] = p - 1; r[A] = 1
    gcd = E.pgcd(E.ptrim(r, p), g, p)
    return len(gcd) - 1 > (2 if A % 3 == 0 else 0)


def scan(orders, primes):
    sets = {}
    cells = 0
    for A in orders:
        lst = []
        for p in primes:
            assert A % p != 0
            cells += 1
            if is_exception(A, p):
                lst.append(p)
        sets[A] = lst
    return sets, cells


def main():
    t0 = time.time()
    atlas = json.load(open(os.path.join(HERE, "atlas_t2190.json"), encoding="utf-8"))
    sexc = json.load(open(os.path.join(HERE, "exceptions_t2190.json"), encoding="utf-8"))
    shipped_res = json.load(open(os.path.join(HERE, "results_t2190.json"), encoding="utf-8"))
    assert atlas["schema"] == "ecdlp.t2190.atlas/1" and sexc["schema"] == "ecdlp.t2190.exceptions/1"
    assert atlas["A_range"] == [A_MIN, A_MAX] and atlas["p_range"] == [P_LO, P_HI]
    assert atlas["orders"] == BLOCK_ORDERS and atlas["cells"] == PRED_CELLS == 5140
    primes = [n for n in range(P_LO, P_HI + 1) if E.is_prime(n)]
    assert len(primes) == 257 and atlas["primes"] == primes
    sets, cells = scan(BLOCK_ORDERS, primes)
    assert cells == PRED_CELLS == 5140 and sets == PRED_SETS, "block per-order sets mismatch"
    exc_cells = [(A, p) for A in BLOCK_ORDERS for p in sets[A]]
    exc_primes = sorted(set(p for A, p in exc_cells))
    clean = [p for p in primes if p not in set(exc_primes)]
    assert len(exc_cells) == PRED_EXCEPTION_CELLS == 116
    assert len(exc_primes) == PRED_EXCEPTION_PRIMES == 96
    assert len(clean) == PRED_CLEAN_PRIMES == 161
    assert sum(1 for A in BLOCK_ORDERS if sets[A]) == PRED_EXCEPTION_ORDERS == 20
    assert atlas["exception_sets_by_A"] == {str(A): sets[A] for A in BLOCK_ORDERS}
    assert atlas["exception_primes"] == exc_primes and atlas["clean_controls"] == clean
    assert atlas["scan_bitrows"] == {str(A): "".join("1" if p in set(sets[A]) else "0" for p in primes) for A in BLOCK_ORDERS}
    assert hashlib.sha256(json.dumps(clean, separators=(",", ":")).encode()).hexdigest() == shipped_res["clean_controls_sha256"]
    dmap = {(A, p): E.ord_mod(p, A) for A, p in exc_cells}
    dhist = Counter(dmap[(A, p)] for A, p in exc_cells)
    assert dict(dhist) == PRED_D_HIST
    non_split = sorted([A, p, dmap[(A, p)]] for A, p in exc_cells if dmap[(A, p)] > 1)
    assert [tuple(x) for x in non_split] == [tuple(x) for x in PRED_NONSPLIT] and atlas["non_split_cells"] == non_split
    assert len(non_split) == PRED_NONSPLIT_CELLS == 40
    split_count = sum(1 for A, p in exc_cells if dmap[(A, p)] == 1)
    assert split_count == PRED_SPLIT_CELLS == 76
    unique_pd = set((p, dmap[(A, p)]) for A, p in exc_cells)
    fresh_mod_keys = sorted(set((p, dmap[(A, p)]) for A, p in exc_cells if dmap[(A, p)] > 1))
    shipped_mod = {tuple(int(x) for x in k.split(",")): v for k, v in atlas["field_moduli"].items()}
    assert sorted(shipped_mod) == fresh_mod_keys and len(shipped_mod) == 37 and len(unique_pd) == 109
    for (p, d), h in shipped_mod.items():
        assert len(h) == d + 1 and h[-1] % p == 1 and E.is_irreducible(h, p), ("Rabin", p, d, h)
    assert max(dmap.values()) == 6 and dmap[(112, 257)] == 6
    # local split-witness table
    split_local = {}; local_no_primes = []; local_no_cells = []
    for p in exc_primes:
        orders = [A for A in BLOCK_ORDERS if p in sets[A]]
        ords = [[A, dmap[(A, p)]] for A in orders]
        sw = [A for A in orders if (p - 1) % A == 0]
        divs = [A for A in BLOCK_ORDERS if (p - 1) % A == 0]
        holds = len(sw) > 0
        split_local[str(p)] = {"exception_orders": orders, "ord_degrees": ords,
                               "split_witness_orders": sw, "all_divisors_101_120": divs,
                               "split_claim_holds": holds}
        if not holds:
            local_no_primes.append(p); local_no_cells.extend([[A, p, dmap[(A, p)]] for A in orders])
    local_no_cells.sort()
    assert split_local == atlas["split_witness_local"], "local split table mismatch"
    assert local_no_primes == PRED_LOCAL_NO_SPLIT_PRIMES and local_no_cells == sorted(PRED_LOCAL_NO_SPLIT_CELLS)
    local_holds_primes = len(exc_primes) - len(local_no_primes)
    local_holds_cells = len(exc_cells) - len(local_no_cells)
    assert local_holds_primes == 72 and local_holds_cells == 89 and len(local_no_cells) == 27
    assert atlas["local_split_summary"] == {"holds_primes": local_holds_primes, "holds_cells": local_holds_cells,
                                            "counterexample_primes": local_no_primes, "counterexample_cells": local_no_cells}
    # fresh global scan A in [2,120]
    sets_global, cells_global = scan(ALL_ORDERS, primes)
    assert cells_global == 119 * 257 == 30583
    global_exc_cells = [(A, p) for A in ALL_ORDERS for p in sets_global[A]]
    global_exc_primes = sorted(set(p for A, p in global_exc_cells))
    assert len(global_exc_cells) == PRED_ALL_A120_EXC_CELLS == 444
    assert len(global_exc_primes) == PRED_ALL_A120_EXC_PRIMES == 166
    gs = atlas["global_split_summary"]
    assert gs["global_exception_sets_by_A"] == {str(A): sets_global[A] for A in ALL_ORDERS if sets_global[A]}, "global sets mismatch"
    split_global = {}; block_global_no = []
    for p in exc_primes:
        orders = [A for A in ALL_ORDERS if p in sets_global[A]]
        ords = [[A, E.ord_mod(p, A)] for A in orders]
        sw = [A for A in orders if (p - 1) % A == 0]
        holds = len(sw) > 0
        split_global[str(p)] = {"exception_orders_2_120": orders, "ord_degrees_2_120": ords,
                                "split_witness_orders_2_120": sw, "global_holds": holds}
        if not holds:
            block_global_no.append(p)
    assert split_global == atlas["split_witness_global"], "global split table mismatch"
    assert block_global_no == PRED_GLOBAL_BLOCK_NO_SPLIT_PRIMES == [1181]
    all_no_split = []
    for p in global_exc_primes:
        orders = [A for A in ALL_ORDERS if p in sets_global[A]]
        if not [A for A in orders if (p - 1) % A == 0]:
            all_no_split.append(p)
    assert all_no_split == PRED_ALL_A120_NO_SPLIT_PRIMES == [263, 1181]
    resolved_local = sorted(p for p in local_no_primes if p != 1181)
    assert len(resolved_local) == 23
    ce_details = {}
    for p in all_no_split:
        orders = [A for A in ALL_ORDERS if p in sets_global[A]]
        ce_details[str(p)] = {"exception_orders_2_120": orders,
                              "ord_degrees_2_120": [[A, E.ord_mod(p, A)] for A in orders],
                              "split_witness_orders_2_120": [], "p_minus_1": p - 1,
                              "in_block_101_120": p in set(exc_primes)}
    assert ce_details["1181"]["exception_orders_2_120"] == [120] and ce_details["1181"]["ord_degrees_2_120"] == [[120, 2]]
    assert ce_details["263"]["exception_orders_2_120"] == [91] and ce_details["263"]["ord_degrees_2_120"] == [[91, 3]]
    assert gs == {
        "refined_hypothesis": "every exception prime has a split exception order somewhere in A<=120",
        "holds": False, "block_exception_primes": len(exc_primes), "block_holds_primes": len(exc_primes) - 1,
        "block_counterexample_primes": block_global_no,
        "all_A120_exception_cells": len(global_exc_cells), "all_A120_exception_primes": len(global_exc_primes),
        "all_A120_no_split_primes": all_no_split, "resolved_local_counterexample_primes": resolved_local,
        "counterexample_details": ce_details,
        "global_exception_sets_by_A": {str(A): sets_global[A] for A in ALL_ORDERS if sets_global[A]},
    }
    # all 116 exception cells: fields, roots, mu_A, close2/close3, direct gcd degrees
    entries = sexc["entries"]
    assert len(entries) == 116
    ent_by = {(e["A"], e["p"]): e for e in entries}
    assert sorted(ent_by) == sorted(exc_cells)
    total_c3 = total_univ = total_extra = cells_univ = frob_ok = 0
    c3_hist = Counter(); extra_hist = Counter(); gcd_hist = Counter()
    for (A, p) in sorted(exc_cells):
        e = ent_by[(A, p)]
        d = dmap[(A, p)]
        assert e["d"] == d
        h = shipped_mod[(p, d)] if d > 1 else None
        g = E.find_root(A, p, h)
        assert E.exact_order(g, A, h, p)
        assert e["g"] == [int(x) for x in g], ("root", A, p)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, h, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A and mu[0] == [1]
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, h, p)) == mu_t[i + 1], ("closure", A, p)
        assert tuple(E.pmulmod(mu[A - 1], g, h, p)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], h, p)) == one_t, ("inverse", A, p)
        assert ((p - 1,) in set(mu_t)) == (A % 2 == 0)
        c2 = 1 if A % 2 == 0 else 0
        if c2:
            assert mu[A // 2] == [p - 1] and E.fadd([1], mu[A // 2], p) == [0]
        assert e["c2"] == c2
        c3 = sorted(E.close3_fast(mu, h, p))
        assert e["c3"] == len(c3)
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
        univ_list = sorted(universal)
        if universal:
            cells_univ += 1; assert universal.issubset(set(c3))
        assert e["universal_pairs"] == [list(x) for x in univ_list]
        extra = [pr for pr in c3 if pr not in universal]
        assert len(extra) >= 1 and len(c3) == len(extra) + len(univ_list)
        assert e["extra_count"] == len(extra)
        total_c3 += len(c3); total_univ += len(univ_list); total_extra += len(extra)
        c3_hist[len(c3)] += 1; extra_hist[len(extra)] += 1
        fresh_pairs = []; gds = []
        for (a, b) in extra:
            gd = E.gcd_degree(A, p, a, b)
            gds.append(gd); gcd_hist[gd] += 1
            fresh_pairs.append([a, b, gd])
        assert e["pairs"] == fresh_pairs, ("pair records", A, p)
        assert e["max_gcd_degree"] == max(gds)
        eset = set(extra)
        assert set(((p * a) % A, (p * b) % A) for a, b in eset) == eset, ("frob", A, p)
        frob_ok += 1
    assert total_c3 == 1792 and total_univ == 112 and cells_univ == 56 and total_extra == 1680
    assert frob_ok == 116
    assert dict(gcd_hist) == {1: 1119, 2: 474, 3: 30, 4: 45, 6: 12} and max(gcd_hist) == 6
    result = {
        "ok": True, "A_min": A_MIN, "A_max": A_MAX, "p_range": [P_LO, P_HI], "orders": len(BLOCK_ORDERS),
        "primes": len(primes), "cells": cells,
        "exception_orders_count": sum(1 for A in BLOCK_ORDERS if sets[A]),
        "exception_cells": len(entries), "exception_primes_count": len(exc_primes),
        "clean_controls_count": len(clean),
        "exception_sets_by_A": {str(A): sets[A] for A in BLOCK_ORDERS if sets[A]},
        "clean_controls_sha256": hashlib.sha256(json.dumps(clean, separators=(",", ":")).encode()).hexdigest(),
        "split_cells_count": split_count, "non_split_cells_count": len(non_split),
        "factor_degree_hist": {str(k): dhist[k] for k in sorted(dhist)},
        "unique_pd_count": len(unique_pd), "non_split_unique_pd_count": len(shipped_mod),
        "non_split_cells": non_split,
        "cells_with_3divA": cells_univ, "universal_pairs_present": total_univ,
        "c3_total": total_c3, "actual_extra_pairs": total_extra,
        "c3_hist": {str(k): c3_hist[k] for k in sorted(c3_hist)},
        "extra_per_cell_hist": {str(k): extra_hist[k] for k in sorted(extra_hist)},
        "gcd_degree_hist": {str(k): gcd_hist[k] for k in sorted(gcd_hist)},
        "max_gcd_degree": max(gcd_hist),
        "local_split_holds_primes": local_holds_primes, "local_split_holds_cells": local_holds_cells,
        "local_split_counterexample_primes": local_no_primes,
        "local_split_counterexample_cells_count": len(local_no_cells),
        "global_block_split_holds_primes": len(exc_primes) - 1,
        "global_block_counterexample_primes": block_global_no,
        "all_A120_exception_cells": len(global_exc_cells),
        "all_A120_exception_primes": len(global_exc_primes),
        "all_A120_no_split_primes": all_no_split,
        "resolved_local_counterexample_primes_count": len(resolved_local),
        "refined_global_split_hypothesis_holds": False,
        "refined_global_split_hypothesis_verdict": "refutes",
        "atlas_predictions_verdict": "supports",
        "frobenius_extra_closed_cells": frob_ok,
        "all_exception_cells_nonempty": True,
        "all_3divA_universal_present": True,
        "named_discrepancies": [],
        "H_verdict": "refutes",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    assert shipped_res == result, ("results mismatch", [k for k in result if shipped_res.get(k) != result[k]])
    print("T-2190 verifier OK: block 5140 cells/116 exc/96 primes/161 clean, d hist {1:76,2:35,3:3,4:1,6:1}, 37 Rabin moduli, c3 1792=112 univ+1680 extra, gcd hist {1:1119,2:474,3:30,4:45,6:12}; local split holds 72/96 primes (89 cells), 24 local failure primes/27 cells; global A<=120 30583 cells/444 exc/166 primes, block global counterexample [1181], all-A120 no-split [263,1181]; %.2fs"
          % (time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
