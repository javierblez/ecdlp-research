#!/usr/bin/env python3
"""T-2171 stdlib verifier: control-prime atlas block A in [81,120], p in [201,2000].

Reads shipped artifacts (atlas_t2171.json, exceptions_t2171.json, results_t2171.json,
preds_t2171.py) and recomputes from scratch:
  * fresh root-GCD criterion scan over 40 orders x 257 primes = 10,280 cells; all
    per-order exception sets, bitrows, 226 exception cells, 39 nonempty orders (89
    empty), 147 exception primes and 110 clean controls;
  * factor degrees ord_A(p) histogram {1:154,2:60,3:9,4:2,6:1}, 72 non-split cells
    and Rabin certification of all 57 monic irreducible moduli (d>1, max d=6);
  * split-witness/ord tables for all 147 exception primes (127 holds / 20 fail over
    29 cells; 17 primes with no divisor A in [81,120] of p-1; 761,911,1181 have only
    non-exception divisors 95,91,118);
  * all 226 exception cells: certified field, explicit primitive A-th root, |mu_A|=A,
    closure/inverses, (-1 in mu_A) iff 2|A, c2, close2/close3 census, 206 universal
    pairs in 103 cells with 3|A, 2,823 extra pairs, direct F_p gcd degrees, histogram
    {1:1929,2:738,3:75,4:66,6:15}, max 6, Frobenius closure 226/226;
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
from preds_t2171 import (PRED_SETS, PRED_NONSPLIT, PRED_D_HIST, PRED_CELLS, PRED_EXCEPTION_CELLS,
                         PRED_EXCEPTION_PRIMES, PRED_CLEAN_PRIMES, PRED_EXCEPTION_ORDERS,
                         PRED_NONSPLIT_CELLS, PRED_UNIQUE_PD, PRED_NONSPLIT_UNIQUE_PD,
                         PRED_C3_TOTAL, PRED_UNIVERSAL_TOTAL, PRED_UNIVERSAL_CELLS, PRED_EXTRA_TOTAL,
                         PRED_C3_HIST, PRED_EXTRA_HIST, PRED_GCD_HIST, PRED_MAX_GCD,
                         PRED_SPLIT_HOLD_PRIMES, PRED_COUNTER_PRIMES, PRED_COUNTER_CELLS,
                         PRED_NO_DIV_PRIMES, PRED_WITH_DIV_NONEXC)

A_MIN, A_MAX = 81, 120
ORDERS = list(range(A_MIN, A_MAX + 1))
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
for A in ORDERS:
    E.PHI[A] = PHIS[A]


def primes_in(lo, hi):
    return [n for n in range(lo, hi + 1) if E.is_prime(n)]


def is_exception(A, p):
    assert A % p != 0
    g = [math.comb(A, k) % p for k in range(A + 1)]
    c = 1 if A % 2 == 0 else p - 1
    g[0] = (g[0] - c) % p
    g = E.ptrim(g, p)
    r = [0] * (A + 1); r[0] = p - 1; r[A] = 1
    gcd = E.pgcd(E.ptrim(r, p), g, p)
    return len(gcd) - 1 > (2 if A % 3 == 0 else 0)


def criterion_scan(primes):
    sets = {}
    cells = 0
    for A in ORDERS:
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
    atlas = json.load(open(os.path.join(HERE, "atlas_t2171.json"), encoding="utf-8"))
    sexc = json.load(open(os.path.join(HERE, "exceptions_t2171.json"), encoding="utf-8"))
    shipped_res = json.load(open(os.path.join(HERE, "results_t2171.json"), encoding="utf-8"))
    assert atlas["schema"] == "ecdlp.t2171.atlas/1" and sexc["schema"] == "ecdlp.t2171.exceptions/1"
    assert atlas["A_range"] == [A_MIN, A_MAX] and atlas["p_range"] == [P_LO, P_HI]
    assert atlas["orders"] == ORDERS and atlas["cells"] == PRED_CELLS == 10280
    primes = primes_in(P_LO, P_HI)
    assert len(primes) == 257 and atlas["primes"] == primes
    sets, cells = criterion_scan(primes)
    assert cells == PRED_CELLS == 40 * 257
    assert sets == PRED_SETS, "per-order sets mismatch vs pre-registered"
    exc_cells = [(A, p) for A in ORDERS for p in sets[A]]
    exc_primes = sorted(set(p for A, p in exc_cells))
    clean = [p for p in primes if p not in set(exc_primes)]
    assert len(exc_cells) == PRED_EXCEPTION_CELLS == 226
    assert len(exc_primes) == PRED_EXCEPTION_PRIMES == 147
    assert len(clean) == PRED_CLEAN_PRIMES == 110
    assert sum(1 for A in ORDERS if sets[A]) == PRED_EXCEPTION_ORDERS == 39 and sets[89] == []
    assert atlas["exception_sets_by_A"] == {str(A): sets[A] for A in ORDERS}
    assert atlas["exception_primes"] == exc_primes and atlas["clean_controls"] == clean
    assert atlas["scan_bitrows"] == {str(A): "".join("1" if p in set(sets[A]) else "0" for p in primes) for A in ORDERS}
    assert hashlib.sha256(json.dumps(clean, separators=(",", ":")).encode()).hexdigest() == shipped_res["clean_controls_sha256"]
    dmap = {(A, p): E.ord_mod(p, A) for A, p in exc_cells}
    dhist = Counter(dmap[(A, p)] for A, p in exc_cells)
    assert dict(dhist) == PRED_D_HIST
    non_split = sorted([A, p, dmap[(A, p)]] for A, p in exc_cells if dmap[(A, p)] > 1)
    assert [tuple(x) for x in non_split] == PRED_NONSPLIT and atlas["non_split_cells"] == non_split
    assert len(non_split) == PRED_NONSPLIT_CELLS == 72
    split_count = sum(1 for A, p in exc_cells if dmap[(A, p)] == 1)
    assert split_count == 154
    unique_pd = set((p, dmap[(A, p)]) for A, p in exc_cells)
    assert len(unique_pd) == PRED_UNIQUE_PD == 184
    fresh_mod_keys = sorted(set((p, dmap[(A, p)]) for A, p in exc_cells if dmap[(A, p)] > 1))
    shipped_mod = {tuple(int(x) for x in k.split(",")): v for k, v in atlas["field_moduli"].items()}
    assert sorted(shipped_mod) == fresh_mod_keys and len(shipped_mod) == PRED_NONSPLIT_UNIQUE_PD == 57
    for (p, d), h in shipped_mod.items():
        assert len(h) == d + 1 and h[-1] % p == 1 and E.is_irreducible(h, p), ("Rabin", p, d, h)
    # split-witness / ord tables
    split_table = {}; counter_primes = []; counter_cells = []; no_div_primes = []; with_div_nonexc = {}
    for p in exc_primes:
        orders = [A for A in ORDERS if p in sets[A]]
        ords = [[A, dmap[(A, p)]] for A in orders]
        sw = [A for A in orders if (p - 1) % A == 0]
        divs = [A for A in ORDERS if (p - 1) % A == 0]
        holds = len(sw) > 0
        split_table[str(p)] = {"exception_orders": orders, "ord_degrees": ords,
                               "split_witness_orders": sw, "all_divisors_81_120": divs,
                               "split_claim_holds": holds}
        if not holds:
            counter_primes.append(p); counter_cells.extend([[A, p, dmap[(A, p)]] for A in orders])
            if not divs:
                no_div_primes.append(p)
            else:
                with_div_nonexc[str(p)] = divs
    counter_cells.sort()
    assert split_table == atlas["split_witness"], "split-witness table mismatch"
    assert counter_primes == PRED_COUNTER_PRIMES and counter_cells == sorted(PRED_COUNTER_CELLS)
    assert no_div_primes == PRED_NO_DIV_PRIMES and with_div_nonexc == PRED_WITH_DIV_NONEXC
    holds_primes = len(exc_primes) - len(counter_primes)
    holds_cells = len(exc_cells) - len(counter_cells)
    assert holds_primes == PRED_SPLIT_HOLD_PRIMES == 127 and holds_cells == 197 and len(counter_cells) == 29
    assert atlas["split_claim_summary"] == {
        "claim": "every one of the 147 exception primes has at least one split exception order A | (p-1) among its exception orders in [81,120]",
        "holds": False, "holds_primes": holds_primes, "holds_cells": holds_cells,
        "counterexample_primes": counter_primes, "counterexample_cells": counter_cells,
        "no_divisor_81_120_primes": no_div_primes, "with_divisor_non_exception": PRED_WITH_DIV_NONEXC,
    }
    # all 226 exception cells: fields, roots, mu_A, close2/close3, direct gcd degrees
    entries = sexc["entries"]
    assert len(entries) == 226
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
    assert total_c3 == PRED_C3_TOTAL == 3029 and total_univ == PRED_UNIVERSAL_TOTAL == 206
    assert cells_univ == PRED_UNIVERSAL_CELLS == 103 and total_extra == PRED_EXTRA_TOTAL == 2823
    assert frob_ok == 226
    assert dict(c3_hist) == PRED_C3_HIST and dict(extra_hist) == PRED_EXTRA_HIST
    assert dict(gcd_hist) == PRED_GCD_HIST and max(gcd_hist) == PRED_MAX_GCD == 6
    result = {
        "ok": True, "A_min": A_MIN, "A_max": A_MAX, "p_range": [P_LO, P_HI], "orders": len(ORDERS),
        "primes": len(primes), "cells": cells,
        "exception_orders_count": sum(1 for A in ORDERS if sets[A]),
        "exception_cells": len(entries), "exception_primes_count": len(exc_primes),
        "clean_controls_count": len(clean),
        "exception_sets_by_A": {str(A): sets[A] for A in ORDERS if sets[A]},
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
        "split_witness_claim_holds": False, "split_witness_holds_primes": holds_primes,
        "split_witness_holds_cells": holds_cells,
        "split_witness_counterexample_primes": counter_primes,
        "split_witness_counterexample_cells": counter_cells,
        "no_divisor_81_120_primes": no_div_primes,
        "with_divisor_non_exception": PRED_WITH_DIV_NONEXC,
        "frobenius_extra_closed_cells": frob_ok,
        "all_exception_cells_nonempty": True,
        "all_3divA_universal_present": True,
        "H_verdict": "supports",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    assert shipped_res == result, ("shipped results mismatch", [k for k in result if shipped_res.get(k) != result[k]])
    print("T-2171 verifier OK: 10280 cells, 226 exception/147 primes/110 clean, d hist {1:154,2:60,3:9,4:2,6:1}, 72 non-split (57 Rabin moduli), c3 3029=206 univ+2823 extra, gcd hist {1:1929,2:738,3:75,4:66,6:15}, frob 226/226; split holds 127 primes/197 cells, 20 counterexample primes/29 cells %s; %.2fs"
          % (counter_primes, time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
