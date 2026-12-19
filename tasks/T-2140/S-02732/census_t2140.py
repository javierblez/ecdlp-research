#!/usr/bin/env python3
"""T-2140 producer: control-prime atlas extension to primes 2001..10000 for A<=50.
Fresh stdlib code; no peer code executed.  Reads t2117_atlas.json as data only.
Writes atlas_t2140.json, exceptions_t2140.json, results_t2140.json and prints
compact ECDLP_RESULT_JSON (<6 KB)."""
import json, math, os, sys, time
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


def poly_pow_xa_minus1(A, p):
    r = [0] * (A + 1); r[0] = p - 1; r[A] = 1
    return E.ptrim(r, p)


def is_exception(A, p):
    """p not dividing A: p | some nonzero Res(Phi_A,f_{a,b}) iff
    deg gcd(X^A-1,(X+1)^A-(-1)^A) mod p > 2*[3|A]."""
    assert A % p != 0
    g = [math.comb(A, k) % p for k in range(A + 1)]
    c = 1 if A % 2 == 0 else p - 1
    g[0] = (g[0] - c) % p
    g = E.ptrim(g, p)
    xa = poly_pow_xa_minus1(A, p)
    gcd = E.pgcd(xa, g, p)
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
    outdir = HERE if len(sys.argv) < 2 else sys.argv[1]
    t0 = time.time()
    p201 = primes_in(201, 2000)
    assert len(p201) == 257
    pbig = primes_in(P_LO, P_HI)
    assert len(pbig) == 926 and all(p > 50 for p in pbig)
    # T-2117 comparison p 201..2000
    ref = json.load(open(os.path.join(HERE, "t2117_atlas.json"), encoding="utf-8"))
    assert ref["p"] == p201
    sets_201, cells_201 = criterion_scan(p201)
    assert cells_201 == 12593
    exc_sets_ref = {k: sorted(v) for k, v in ref["e"].items()}
    exc_sets_201 = {k: v for k, v in sets_201.items() if v}
    assert exc_sets_201 == exc_sets_ref, ("T-2117 sets mismatch", [k for k in exc_sets_ref if exc_sets_ref[k] != exc_sets_201.get(k)])
    exc_primes_201 = sorted(set(p for v in exc_sets_201.values() for p in v))
    assert exc_primes_201 == sorted(ref["pr"]) and len(exc_primes_201) == 60
    clean_201 = sorted(p for p in p201 if p not in set(exc_primes_201))
    assert clean_201 == sorted(ref["cl"]) and len(clean_201) == 197
    t_ref = time.time()
    # main scan p 2001..10000
    sets_new, cells_new = criterion_scan(pbig)
    assert cells_new == 49 * 926 == 45374
    exc_primes = sorted(set(p for v in sets_new.values() for p in v))
    exc_cells = [(int(A), p) for A, v in sets_new.items() for p in v]
    exc_primes_set = set(exc_primes)
    clean_new = sorted(p for p in pbig if p not in exc_primes_set)
    # split witness orders
    witness = {}
    for p in exc_primes:
        orders_p = sorted(A for A in ORDERS if p in sets_new[str(A)])
        sp = [A for A in orders_p if (p - 1) % A == 0]
        assert sp, ("no split witness", p, orders_p)
        witness[str(p)] = {"exception_orders": orders_p, "split_witness_orders": sp}
    assert all(A % p != 0 and (p - 1) % A == 0 for A, p in exc_cells), ("not d1", [(A, p) for A, p in exc_cells if (p - 1) % A != 0])
    # field census on exception cells
    entries = []
    total_c3 = total_univ = total_extra = total_over = 0
    vp_hist = Counter(); gcd_hist = Counter()
    law_bad = []; over_list = []; cells_univ = 0; max_vp_cells = []
    for (A, p) in sorted(exc_cells, key=lambda x: (x[1], x[0])):
        assert A <= 50 < p and (p - 1) % A == 0
        # field F_p; primitive A-th root
        g = E.find_root(A, p, None)
        assert E.exact_order(g, A, None, p)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, None, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, None, p)) == mu_t[i + 1]
        assert tuple(E.pmulmod(mu[A - 1], g, None, p)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], None, p)) == one_t
        minus_one = tuple([p - 1])
        assert (minus_one in set(mu_t)) == (A % 2 == 0)
        c2 = 1 if A % 2 == 0 else 0
        if c2:
            assert mu[A // 2] == [p - 1]
        c3 = sorted(E.close3_fast(mu, None, p))
        total_c3 += len(c3)
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
        univ_list = sorted(universal)
        if universal:
            cells_univ += 1; assert universal.issubset(set(c3))
        total_univ += len(univ_list)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(c3) == len(extra) + len(univ_list)
        total_extra += len(extra)
        assert len(extra) > 0
        pairs = []
        cell_vps = []
        res_tab = E.resultants_table(A, extra)
        for (a, b) in extra:
            r = res_tab[(a, b)]
            v = E.vp(r, p)
            gd = E.gcd_degree(A, p, a, b)
            vp_hist[v] += 1; gcd_hist[gd] += 1; cell_vps.append(v)
            if v != gd:
                law_bad.append([A, p, a, b, str(r), v, gd])
            if v > gd:
                over_list.append([A, p, a, b, str(r), v, gd])
            pairs.append([a, b, str(r), v, gd])
        mv = max(cell_vps)
        max_vp_cells.append([A, p, mv])
        entries.append({"A": A, "p": p, "d": 1, "g": [int(g[0])], "c2": c2, "c3": len(c3),
                        "universal_pairs": [list(x) for x in univ_list], "extra_count": len(extra),
                        "max_vp": mv, "max_gcd_degree": max(gd for _, _, _, _, gd in pairs),
                        "pairs": pairs})
    assert cells_new == 45374
    assert len(exc_primes) == 28, len(exc_primes)
    assert len(clean_new) == 898, len(clean_new)
    assert len(entries) == 36 and total_univ == 18 and cells_univ == 9 and total_extra == 195 and total_c3 == 213
    assert total_over == 0 and not law_bad
    assert dict(vp_hist) == {1: 192, 2: 3}
    assert sorted([x for x in max_vp_cells if x[2] == 2]) == [[39, 2731, 2]]
    assert all(x[2] == 1 for x in max_vp_cells if x != [39, 2731, 2])
    # write artifacts
    atlas = {"schema": "ecdlp.t2140.atlas/1", "p_lo": P_LO, "p_hi": P_HI, "orders": ORDERS,
             "primes": pbig, "exception_sets_by_A": {A: sets_new[A] for A in sets_new if sets_new[A]},
             "exception_primes": exc_primes, "clean_controls": clean_new,
             "split_witness": witness, "cells": cells_new,
             "t2117_comparison": {"p_lo": 201, "p_hi": 2000, "primes": len(p201), "cells": cells_201,
                                   "exception_cells": len(ref["cells"]),
                                   "exception_primes": len(exc_primes_201), "clean_controls": len(clean_201),
                                   "exception_sets_match": True, "clean_list_match": True}}
    with open(os.path.join(outdir, "atlas_t2140.json"), "w", encoding="utf-8") as fh:
        json.dump(atlas, fh, separators=(",", ":"), sort_keys=True)
    with open(os.path.join(outdir, "exceptions_t2140.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2140.exceptions/1",
                   "note": "pairs [a,b,resultant_string,v_p,deg_gcd]; universal zero-resultant pairs listed separately; all d=1 fields F_p",
                   "entries": entries}, fh, separators=(",", ":"), sort_keys=True)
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
        "clean_controls_sha256": __import__("hashlib").sha256(json.dumps(clean_new, separators=(",", ":")).encode()).hexdigest(),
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
    with open(os.path.join(outdir, "results_t2140.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
    print("T-2140 producer: p<=2000 compare %d cells/%d exc primes/%d clean; p2001..10000 %d primes %d cells, %d exception cells/%d primes/%d clean, extra %d law_ok %d vp %s; %.1fs"
          % (cells_201, len(exc_primes_201), len(clean_201), len(pbig), cells_new, len(entries), len(exc_primes),
             len(clean_new), total_extra, total_extra - len(law_bad), dict(sorted(vp_hist.items())), time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
