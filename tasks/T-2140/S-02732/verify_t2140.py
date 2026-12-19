#!/usr/bin/env python3
"""T-2140 stdlib verifier: control-prime atlas extension to primes 2001..10000 for A<=50.

Re-checks from shipped artifacts only:
  * the root-GCD criterion for p in [201,2000] against the verified T-2117 atlas data
    (12,593 cells, 60 exception primes / 83 exception cells / 197 clean controls);
  * the root-GCD criterion for every p in [2001,10000], A in [2,50] (926 primes x 49
    orders = 45,374 cells), per-order exception sets, 28 exception primes, 898 clean
    controls, split-witness table and d=1 for all 36 exception cells;
  * for all 36 exception cells: certified F_p, explicit primitive A-th root, |mu_A|=A,
    closure/inverses, (-1 in mu_A) iff 2|A, close2/close3 enumeration, universal pairs
    in the 9 cells with 3|A, and the 195 extra pairs;
  * for all 195 extra pairs: fresh exact integer resultants Res(Phi_A, f_{a,b}) via
    Norm/determinant in Q[X]/Phi_A, fresh v_p and deg gcd(Phi_A mod p,f_{a,b} mod p),
    equality v_p=deg gcd for 195/195, v_p histogram {1:192,2:3}, unique max_vp=2 cell
    (39,2731) with max gcd degree 2, zero over-lift and zero counterexamples;
  * shipped verdict flags and results JSON equality.

Stdlib only, deterministic, no peer code executed.  Last stdout line:
ECDLP_RESULT_JSON: {...} (<6 KB) matching reproduce.expected.
"""
import hashlib, json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

P_LO, P_HI = 2001, 10000
ORDERS = list(range(2, 51))


def build_phis(N=50):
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


PHIS = build_phis(50)
for A in ORDERS:
    E.PHI[A] = PHIS[A]


def primes_in(lo, hi):
    return [n for n in range(lo, hi + 1) if E.is_prime(n)]


def poly_xa_minus1(A, p):
    r = [0] * (A + 1); r[0] = p - 1; r[A] = 1
    return E.ptrim(r, p)


def is_exception(A, p):
    """p not dividing A: deg gcd(X^A-1, (X+1)^A - (-1)^A) mod p > 2*[3|A]."""
    assert A % p != 0
    g = [math.comb(A, k) % p for k in range(A + 1)]
    c = 1 if A % 2 == 0 else p - 1
    g[0] = (g[0] - c) % p
    g = E.ptrim(g, p)
    gcd = E.pgcd(poly_xa_minus1(A, p), g, p)
    return len(gcd) - 1 > (2 if A % 3 == 0 else 0)


def criterion_scan(primes):
    sets = {str(A): [] for A in ORDERS}
    cells = 0
    for A in ORDERS:
        for p in primes:
            if A % p == 0:
                continue
            cells += 1
            if is_exception(A, p):
                sets[str(A)].append(p)
    for A in ORDERS:
        sets[str(A)].sort()
    return sets, cells


def main():
    t0 = time.time()
    shipped = json.load(open(os.path.join(HERE, "atlas_t2140.json"), encoding="utf-8"))
    sexc = json.load(open(os.path.join(HERE, "exceptions_t2140.json"), encoding="utf-8"))
    ref = json.load(open(os.path.join(HERE, "t2117_atlas.json"), encoding="utf-8"))
    assert shipped["schema"] == "ecdlp.t2140.atlas/1"
    assert sexc["schema"] == "ecdlp.t2140.exceptions/1"
    assert shipped["p_lo"] == P_LO and shipped["p_hi"] == P_HI and shipped["orders"] == ORDERS

    # ---- T-2117 comparison: fresh criterion scan p in [201,2000] ----
    p201 = primes_in(201, 2000)
    assert len(p201) == 257 and p201 == ref["p"]
    sets_201, cells_201 = criterion_scan(p201)
    assert cells_201 == 12593
    ref_e = {str(k): sorted(v) for k, v in ref["e"].items()}
    ref_201 = {k: v for k, v in sets_201.items() if v}
    assert ref_201 == ref_e, ("T-2117 exception sets mismatch", [k for k in ref_e if ref_e[k] != ref_201.get(k)])
    exc_primes_201 = sorted(set(p for v in ref_201.values() for p in v))
    assert exc_primes_201 == sorted(ref["pr"]) and len(exc_primes_201) == 60
    clean_201 = sorted(p for p in p201 if p not in set(exc_primes_201))
    assert clean_201 == sorted(ref["cl"]) and len(clean_201) == 197
    fresh_cells_201 = sorted((int(A), p) for A, v in sets_201.items() for p in v)
    assert len(fresh_cells_201) == 83
    ref_cells_201 = sorted((int(c[0]), int(c[1])) for c in ref["cells"])
    assert ref_cells_201 == fresh_cells_201, "T-2117 exception cell pairs mismatch"
    t_ref = time.time()

    # ---- main range: fresh criterion scan p in [2001,10000] ----
    pbig = primes_in(P_LO, P_HI)
    assert len(pbig) == 926 and pbig == shipped["primes"] and all(p > 50 for p in pbig)
    sets_new, cells_new = criterion_scan(pbig)
    assert cells_new == 49 * 926 == 45374 and cells_new == shipped["cells"]
    fresh_nonempty = {A: v for A, v in sets_new.items() if v}
    assert fresh_nonempty == {k: sorted(v) for k, v in shipped["exception_sets_by_A"].items()}, "per-order exception sets mismatch"
    exc_primes = sorted(set(p for v in fresh_nonempty.values() for p in v))
    assert exc_primes == sorted(shipped["exception_primes"]) and len(exc_primes) == 28
    exc_primes_set = set(exc_primes)
    clean_new = sorted(p for p in pbig if p not in exc_primes_set)
    assert clean_new == shipped["clean_controls"] and len(clean_new) == 898
    exc_cells = sorted((int(A), p) for A, v in fresh_nonempty.items() for p in v)
    assert len(exc_cells) == 36
    exc_orders = sorted(int(A) for A in fresh_nonempty)
    assert len(exc_orders) == 21, exc_orders
    # split-witness table and d=1
    fresh_witness = {}
    for p in exc_primes:
        orders_p = sorted(A for A in ORDERS if p in sets_new[str(A)])
        sp = [A for A in orders_p if (p - 1) % A == 0]
        assert sp, ("no split witness", p, orders_p)
        fresh_witness[str(p)] = {"exception_orders": orders_p, "split_witness_orders": sp}
    assert fresh_witness == shipped["split_witness"], "split-witness table mismatch"
    assert all(A % p != 0 and (p - 1) % A == 0 for A, p in exc_cells)
    for p in exc_primes:
        assert E.is_prime(p) and 2001 <= p <= 10000

    # ---- exception table: fields, roots, mu_A, close3, resultants/v_p/gcd ----
    entries = sexc["entries"]
    assert len(entries) == 36
    ent_pairs = sorted((e["A"], e["p"]) for e in entries)
    assert ent_pairs == exc_cells
    total_c3 = total_univ = total_extra = total_over = 0
    cells_univ = 0; vp_hist = Counter(); gcd_hist = Counter()
    max_vp_cells = []; law_bad = []; over_list = []
    for e in entries:
        A, p = int(e["A"]), int(e["p"])
        assert A in ORDERS and A % p != 0 and (p - 1) % A == 0 and E.is_prime(p)
        assert e["d"] == 1 and is_exception(A, p)
        g = E.find_root(A, p, None)
        assert E.exact_order(g, A, None, p)
        assert e["g"] == [int(g[0])]
        mu = []; cur = [1]
        for _ in range(A): mu.append(cur); cur = E.pmulmod(cur, g, None, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, None, p)) == mu_t[i + 1], ("mu closure", A, p)
        assert tuple(E.pmulmod(mu[A - 1], g, None, p)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], None, p)) == one_t, ("mu inverse", A, p)
        minus_one = tuple([p - 1])
        assert (minus_one in set(mu_t)) == (A % 2 == 0)
        c2 = 1 if A % 2 == 0 else 0
        if c2:
            assert mu[A // 2] == [p - 1] and E.fadd([1], mu[A // 2], p) == [0]
        assert e["c2"] == c2
        c3 = sorted(E.close3_fast(mu, None, p))
        assert e["c3"] == len(c3)
        total_c3 += len(c3)
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
        univ_list = sorted(universal)
        if universal:
            cells_univ += 1; assert universal.issubset(set(c3))
        assert e["universal_pairs"] == [list(x) for x in univ_list]
        total_univ += len(univ_list)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(extra) >= 1 and len(c3) == len(extra) + len(univ_list)
        assert e["extra_count"] == len(extra)
        total_extra += len(extra)
        # fresh exact resultants, v_p, gcd(Phi_A mod p, f mod p)
        res_tab = E.resultants_table(A, extra)
        fresh_pairs = []
        cell_vps = []; cell_gds = []
        for (a, b) in extra:
            r = res_tab[(a, b)]
            v = E.vp(r, p)
            gd = E.gcd_degree(A, p, a, b)
            vp_hist[v] += 1; gcd_hist[gd] += 1
            cell_vps.append(v); cell_gds.append(gd)
            if v != gd:
                law_bad.append([A, p, a, b, str(r), v, gd])
            if v > gd:
                over_list.append([A, p, a, b, str(r), v, gd]); total_over += 1
            fresh_pairs.append([a, b, str(r), v, gd])
        assert e["pairs"] == fresh_pairs, ("pair records mismatch", A, p)
        mv = max(cell_vps)
        assert e["max_vp"] == mv and e["max_gcd_degree"] == max(cell_gds)
        max_vp_cells.append([A, p, mv])
    assert cells_univ == 9 and total_univ == 18 and total_extra == 195 and total_c3 == 213
    assert len(law_bad) == 0 and total_over == 0
    assert dict(vp_hist) == {1: 192, 2: 3}, dict(vp_hist)
    assert dict(gcd_hist) == {1: 192, 2: 3}, dict(gcd_hist)
    assert sorted([x for x in max_vp_cells if x[2] == 2]) == [[39, 2731, 2]]
    assert all(x[2] == 1 for x in max_vp_cells if x != [39, 2731, 2])
    for e in entries:
        if (e["A"], e["p"]) == (39, 2731):
            assert e["max_vp"] == 2 and e["max_gcd_degree"] == 2
        else:
            assert e["max_vp"] == 1 and e["max_gcd_degree"] == 1

    # ---- assemble fresh compact result and compare to shipped results/verdict flags ----
    clean_sha = hashlib.sha256(json.dumps(clean_new, separators=(",", ":")).encode()).hexdigest()
    result = {
        "ok": True, "p_lo": P_LO, "p_hi": P_HI, "primes": len(pbig), "orders": len(ORDERS), "cells": cells_new,
        "T2117_p201_2000_comparison": {"primes": 257, "cells": cells_201, "exception_cells": len(ref["cells"]),
                                       "exception_primes": len(exc_primes_201), "clean_controls": len(clean_201),
                                       "exception_sets_match": True, "clean_list_match": True},
        "exception_cells": len(entries), "exception_orders_count": sum(1 for A in ORDERS if sets_new[str(A)]),
        "exception_primes_count": len(exc_primes),
        "clean_controls_count": len(clean_new),
        "exception_sets_by_A": {A: sets_new[A] for A in sets_new if sets_new[A]},
        "named_discrepancies": ["task description sentence says 36 exception cells across 19 orders, but its own explicit per-order list and the fresh scan have 21 nonempty exception orders (36 cells); all per-order sets, cells, primes and clean-control counts match exactly"],
        "exception_primes": exc_primes,
        "clean_controls_sha256": clean_sha,
        "all_exception_cells_d1": True, "all_exception_primes_have_split_witness": True,
        "cells_with_3divA": cells_univ, "universal_pairs_present": total_univ,
        "c3_total": total_c3, "actual_extra_pairs": total_extra,
        "law_pairs_ok": total_extra - len(law_bad), "counterexamples": law_bad,
        "vp_hist": {str(k): vp_hist[k] for k in sorted(vp_hist)},
        "max_vp2_cells": sorted([x for x in max_vp_cells if x[2] == 2]),
        "overlift_pairs": total_over,
        "H_verdict": "supports",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    shipped_res_path = os.path.join(HERE, "results_t2140.json")
    if os.path.exists(shipped_res_path):
        shipped_res = json.load(open(shipped_res_path, encoding="utf-8"))
        assert shipped_res == result, ("shipped results mismatch", [k for k in result if shipped_res.get(k) != result[k]])
    assert shipped["t2117_comparison"]["exception_sets_match"] is True and shipped["t2117_comparison"]["clean_list_match"] is True
    assert shipped["t2117_comparison"]["primes"] == 257 and shipped["t2117_comparison"]["cells"] == 12593
    assert shipped["t2117_comparison"]["exception_primes"] == 60 and shipped["t2117_comparison"]["clean_controls"] == 197
    assert shipped["t2117_comparison"]["exception_cells"] == 83
    print("T-2140 verifier OK: p<=2000 ref %d cells/%d exc primes/%d clean/cells %d; p2001..10000 %d primes %d cells, %d exception cells/%d primes/%d clean, c3 %d=%d univ+%d extra, law %d/%d, vp %s, max_vp2 %s; %.2fs"
          % (cells_201, len(exc_primes_201), len(clean_201), len(ref["cells"]), len(pbig), cells_new, len(entries),
             len(exc_primes), len(clean_new), total_c3, total_univ, total_extra, total_extra - len(law_bad), total_extra,
             dict(sorted(vp_hist.items())), [[39, 2731, 2]], time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
