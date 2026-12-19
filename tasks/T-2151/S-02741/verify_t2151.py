#!/usr/bin/env python3
"""T-2151 stdlib verifier: control-prime atlas beyond A<=50 (A in [51,80], p in [201,2000]).

Reads shipped artifacts only and recomputes:
  * fresh root-GCD criterion scan over 30 orders x 257 primes = 7,710 cells; per-order
    exception sets, bitrows, 135 exception cells, 101 exception primes, 156 clean controls;
  * factor degrees ord_A(p), 25 non-split cells (with Rabin-tested monic irreducible moduli
    for all 24 unique (p,d) fields, d=2,3,4,5), 110 split cells;
  * split-witness/ord_A(p) table for all 101 exception primes, and the refutation of the
    claim that every exception prime has a split exception order: 10 counterexample primes
    (11 cells), 7 of which have no divisor A in [51,80] of p-1 at all;
  * for all 135 exception cells: certified field, explicit primitive A-th root, |mu_A|=A,
    closure/inverses, (-1 in mu_A) iff 2|A, c2, close3 enumeration, universal pairs in the
    55 cells with 3|A, extra pairs, exact integer resultants/v_p/gcd degrees for all 1,155
    extra pairs, law v_p=deg gcd 1155/1155, zero over-lift, Frobenius closure;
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

A_MIN, A_MAX = 51, 80
ORDERS = list(range(A_MIN, A_MAX + 1))
P_LO, P_HI = 201, 2000
PRED_NONSPLIT = [
    (51, 239, 2), (51, 883, 2), (52, 233, 2), (55, 683, 4), (60, 271, 2), (60, 331, 2),
    (64, 353, 2), (66, 683, 2), (68, 239, 2), (68, 307, 2), (68, 1597, 2), (72, 241, 3),
    (73, 283, 3), (72, 757, 2), (75, 251, 2), (75, 331, 5), (75, 1601, 2), (76, 419, 2),
    (76, 647, 2), (76, 1483, 2), (77, 683, 3), (78, 521, 2), (80, 257, 4), (80, 281, 2),
    (80, 431, 2),
]
PRED_NONSPLIT = sorted(PRED_NONSPLIT)
EXPECTED_COUNTER_PRIMES = [239, 251, 283, 353, 419, 431, 647, 883, 1597, 1601]
EXPECTED_NO_DIV_PRIMES = [239, 251, 283, 353, 419, 431, 647]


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
    atlas = json.load(open(os.path.join(HERE, "atlas_t2151.json"), encoding="utf-8"))
    sexc = json.load(open(os.path.join(HERE, "exceptions_t2151.json"), encoding="utf-8"))
    shipped_res = json.load(open(os.path.join(HERE, "results_t2151.json"), encoding="utf-8"))
    assert atlas["schema"] == "ecdlp.t2151.atlas/1" and sexc["schema"] == "ecdlp.t2151.exceptions/1"
    assert atlas["A_range"] == [A_MIN, A_MAX] and atlas["p_range"] == [P_LO, P_HI]
    assert atlas["orders"] == ORDERS and atlas["cells"] == 7710
    primes = primes_in(P_LO, P_HI)
    assert len(primes) == 257 and atlas["primes"] == primes
    sets, cells = criterion_scan(primes)
    assert cells == 30 * 257 == 7710
    exc_cells = [(A, p) for A in ORDERS for p in sets[A]]
    exc_primes = sorted(set(p for A, p in exc_cells))
    clean = [p for p in primes if p not in set(exc_primes)]
    assert len(exc_cells) == 135 and len(exc_primes) == 101 and len(clean) == 156
    assert atlas["exception_sets_by_A"] == {str(A): sets[A] for A in ORDERS}, "per-order sets mismatch"
    assert atlas["exception_primes"] == exc_primes and atlas["clean_controls"] == clean
    assert atlas["scan_bitrows"] == {str(A): "".join("1" if p in set(sets[A]) else "0" for p in primes) for A in ORDERS}, "bitrows mismatch"
    assert hashlib.sha256(json.dumps(clean, separators=(",", ":")).encode()).hexdigest() == shipped_res["clean_controls_sha256"]
    # degrees and moduli
    dmap = {(A, p): E.ord_mod(p, A) for A, p in exc_cells}
    factor_hist = Counter(dmap[(A, p)] for A, p in exc_cells)
    assert dict(factor_hist) == {1: 110, 2: 19, 3: 3, 4: 2, 5: 1}
    non_split = sorted([A, p, dmap[(A, p)]] for A, p in exc_cells if dmap[(A, p)] > 1)
    assert [tuple(x) for x in non_split] == PRED_NONSPLIT and atlas["non_split_cells"] == non_split
    split_count = sum(1 for A, p in exc_cells if dmap[(A, p)] == 1)
    assert split_count == 110
    fresh_mod_keys = sorted(set((p, dmap[(A, p)]) for A, p in exc_cells if dmap[(A, p)] > 1))
    shipped_mod = {tuple(int(x) for x in k.split(",")): v for k, v in atlas["field_moduli"].items()}
    assert sorted(shipped_mod) == fresh_mod_keys and len(shipped_mod) == 24
    for (p, d), h in shipped_mod.items():
        assert len(h) == d + 1 and h[-1] % p == 1 and E.is_irreducible(h, p), ("Rabin modulus", p, d, h)
    # split-witness table for all 101 exception primes
    split_table = {}; counter_primes = []; counter_cells = []; no_div_primes = []
    for p in exc_primes:
        orders = [A for A in ORDERS if p in sets[A]]
        ords = [[A, dmap[(A, p)]] for A in orders]
        sw = [A for A in orders if (p - 1) % A == 0]
        divs = [A for A in ORDERS if (p - 1) % A == 0]
        holds = len(sw) > 0
        split_table[str(p)] = {"exception_orders": orders, "ord_degrees": ords,
                               "split_witness_orders": sw, "all_divisors_51_80": divs,
                               "split_claim_holds": holds}
        if not holds:
            counter_primes.append(p); counter_cells.extend([[A, p] for A in orders])
        if not divs:
            no_div_primes.append(p)
    counter_cells.sort()
    assert split_table == atlas["split_witness"], "split-witness table mismatch"
    assert counter_primes == EXPECTED_COUNTER_PRIMES
    assert no_div_primes == EXPECTED_NO_DIV_PRIMES
    holds_primes = len(exc_primes) - len(counter_primes)
    holds_cells = len(exc_cells) - len(counter_cells)
    assert holds_primes == 91 and holds_cells == 124 and len(counter_cells) == 11
    assert atlas["split_claim_summary"] == {
        "claim": "every one of the 101 exception primes has at least one split witness exception order A in [51,80] with A | (p-1)",
        "holds": False, "holds_primes": holds_primes, "holds_cells": holds_cells,
        "counterexample_primes": counter_primes, "counterexample_cells": counter_cells,
        "no_divisor_51_80_primes": no_div_primes,
    }
    # exception cells: fields, roots, mu_A, close2/close3, exact resultants/v_p/gcd
    entries = sexc["entries"]
    assert len(entries) == 135
    ent_by = {(e["A"], e["p"]): e for e in entries}
    assert sorted(ent_by) == sorted(exc_cells)
    total_c3 = total_univ = total_extra = 0
    cells_univ = 0
    extra_hist = Counter(); c3_hist = Counter(); vp_hist = Counter(); gd_hist = Counter()
    law_bad = []; over_pairs = []; frob_ok = 0
    for (A, p) in sorted(exc_cells):
        e = ent_by[(A, p)]
        d = dmap[(A, p)]
        assert e["d"] == d
        h = shipped_mod[(p, d)] if d > 1 else None
        g = E.find_root(A, p, h)
        assert E.exact_order(g, A, h, p)
        assert e["g"] == [int(x) for x in g], ("root record", A, p)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, h, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A and mu[0] == [1]
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, h, p)) == mu_t[i + 1], ("mu closure", A, p)
        assert tuple(E.pmulmod(mu[A - 1], g, h, p)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], h, p)) == one_t, ("mu inverse", A, p)
        assert ((p - 1,) in set(mu_t)) == (A % 2 == 0), ("-1 membership", A, p)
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
        extra_hist[len(extra)] += 1; c3_hist[len(c3)] += 1
        res_tab = E.resultants_table(A, extra)
        fresh_pairs = []; cell_vps = []; cell_gds = []
        for (a, b) in extra:
            r = res_tab[(a, b)]
            assert r != 0
            v = E.vp(r, p); gd = E.gcd_degree(A, p, a, b)
            vp_hist[v] += 1; gd_hist[gd] += 1
            cell_vps.append(v); cell_gds.append(gd)
            if v != gd:
                law_bad.append([A, p, a, b, str(r), v, gd])
            if v > gd:
                over_pairs.append([A, p, a, b, str(r), v, gd])
            fresh_pairs.append([a, b, str(r), v, gd])
        assert e["pairs"] == fresh_pairs, ("pair records", A, p)
        assert e["max_vp"] == max(cell_vps) and e["max_gcd_degree"] == max(cell_gds)
        eset = set(extra)
        assert set(((p * a) % A, (p * b) % A) for a, b in eset) == eset, ("frobenius", A, p)
        frob_ok += 1
    assert total_c3 == 1265 and total_univ == 110 and total_extra == 1155 and cells_univ == 55 and frob_ok == 135
    assert len(law_bad) == 0 and len(over_pairs) == 0
    assert dict(vp_hist) == {1: 900, 2: 231, 3: 9, 4: 9, 5: 3, 6: 3}
    assert dict(gd_hist) == {1: 900, 2: 231, 3: 9, 4: 9, 5: 3, 6: 3}
    assert dict(extra_hist) == {3: 12, 6: 77, 9: 7, 12: 22, 15: 4, 18: 8, 24: 3, 27: 2}
    assert dict(c3_hist) == {3: 6, 5: 6, 6: 45, 8: 32, 9: 4, 11: 3, 12: 14, 14: 8, 15: 4, 18: 2, 20: 6, 24: 3, 27: 2}
    result = {
        "ok": True, "A_min": A_MIN, "A_max": A_MAX, "p_range": [P_LO, P_HI], "orders": len(ORDERS),
        "primes": len(primes), "cells": cells,
        "exception_orders_count": sum(1 for A in ORDERS if sets[A]),
        "exception_cells": len(entries), "exception_primes_count": len(exc_primes),
        "clean_controls_count": len(clean),
        "exception_sets_by_A": {str(A): sets[A] for A in ORDERS if sets[A]},
        "clean_controls_sha256": hashlib.sha256(json.dumps(clean, separators=(",", ":")).encode()).hexdigest(),
        "non_split_cells_count": len(non_split), "split_cells_count": split_count,
        "factor_degree_hist": {str(k): factor_hist[k] for k in sorted(factor_hist)},
        "non_split_cells": non_split,
        "split_witness_claim_holds": False, "split_witness_holds_primes": holds_primes,
        "split_witness_holds_cells": holds_cells,
        "split_witness_counterexample_primes": counter_primes,
        "split_witness_counterexample_cells": counter_cells,
        "no_divisor_51_80_primes": no_div_primes,
        "cells_with_3divA": cells_univ, "universal_pairs_present": total_univ,
        "c3_total": total_c3, "actual_extra_pairs": total_extra,
        "extra_per_cell_hist": {str(k): extra_hist[k] for k in sorted(extra_hist)},
        "c3_hist": {str(k): c3_hist[k] for k in sorted(c3_hist)},
        "gcd_degree_hist": {str(k): gd_hist[k] for k in sorted(gd_hist)},
        "max_gcd_degree": max(gd_hist),
        "exact_resultant_pairs": total_extra,
        "resultant_law_pairs_ok": total_extra - len(law_bad),
        "resultant_law_counterexamples": law_bad,
        "vp_hist": {str(k): vp_hist[k] for k in sorted(vp_hist)},
        "overlift_pairs": len(over_pairs),
        "overlift_list": over_pairs,
        "frobenius_extra_closed_cells": frob_ok,
        "all_exception_cells_nonempty": True,
        "all_3divA_universal_present": True,
        "atlas_predictions_verdict": "supports",
        "split_witness_claim_verdict": "refutes",
        "H_verdict": "refutes",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    assert shipped_res == result, ("shipped results mismatch", [k for k in result if shipped_res.get(k) != result[k]])
    print("T-2151 verifier OK: 7710 cells, 135 exception/101 primes/156 clean, 25 non-split (24 moduli Rabin-tested), c3 1265=110 univ+1155 extra, exact law 1155/1155, vp=gd hist {1:900,2:231,3:9,4:9,5:3,6:3}, 0 over-lift; split claim holds 91 primes/124 cells, REFUTED for 10 primes/11 cells %s (7 with no A in [51,80] dividing p-1); %.2fs"
          % (counter_primes, time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
