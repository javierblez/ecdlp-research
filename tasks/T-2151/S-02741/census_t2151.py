#!/usr/bin/env python3
"""T-2151 producer: control-prime atlas beyond A<=50 (fold orders A in [51,80], primes p in [201,2000]).

Fresh deterministic stdlib-only code; no peer code executed.  Scans all 30 orders x 257 primes
= 7,710 cells with the root-GCD criterion, certifies fields F_{p^d} (Rabin-tested moduli for
d>1) and primitive A-th roots for all 135 exception cells, enumerates mu_A closure/inverses,
close2/close3 pairs with universal pair separation, exact integer resultants/v_p/gcd degrees
for all extra pairs, split-witness/ord_A(p) tables, and writes atlas_t2151.json,
exceptions_t2151.json, results_t2151.json.  Prints compact ECDLP_RESULT_JSON (<6 KB)."""
import hashlib, json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

A_MIN, A_MAX = 51, 80
ORDERS = list(range(A_MIN, A_MAX + 1))
P_LO, P_HI = 201, 2000

PRED_SETS = {
    51: [239, 307, 883, 1429], 52: [233, 313, 521, 677, 1301, 1613], 53: [1697],
    54: [271, 379, 433, 487, 757, 811, 919], 55: [331, 683, 1871],
    56: [281, 337, 449, 617, 673, 953], 57: [229, 457, 571], 58: [233, 349, 1103],
    59: [709, 827], 60: [241, 271, 331, 421, 601, 661, 1321], 61: [367, 1831],
    62: [311, 373, 683, 1117, 1489], 63: [379], 64: [257, 353, 449, 641], 65: [521],
    66: [331, 397, 463, 661, 683, 859, 1453], 67: [269, 1609],
    68: [239, 307, 409, 613, 953, 1597], 69: [277, 691, 829, 967, 1933],
    70: [211, 281, 421, 631, 701, 911], 71: [569, 853],
    72: [241, 433, 757, 937, 1009, 1297, 1873], 73: [283, 293, 439, 1607, 1753],
    74: [223, 593, 1259, 1481, 1777, 1999], 75: [251, 331, 601, 751, 1601, 1801],
    76: [229, 419, 457, 647, 761, 1483], 77: [463, 617, 683],
    78: [313, 521, 547, 859, 937, 1171, 1249, 1483], 79: [317, 1423],
    80: [241, 257, 281, 401, 431, 641, 881, 1201, 1361],
}
PRED_NONSPLIT = [
    (51, 239, 2), (51, 883, 2), (52, 233, 2), (55, 683, 4), (60, 271, 2), (60, 331, 2),
    (64, 353, 2), (66, 683, 2), (68, 239, 2), (68, 307, 2), (68, 1597, 2), (72, 241, 3),
    (72, 757, 2), (73, 283, 3), (75, 251, 2), (75, 331, 5), (75, 1601, 2), (76, 419, 2),
    (76, 647, 2), (76, 1483, 2), (77, 683, 3), (78, 521, 2), (80, 257, 4), (80, 281, 2),
    (80, 431, 2),
]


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
    """p not dividing A: deg gcd(X^A-1,(X+1)^A-(-1)^A) mod p > 2*[3|A]."""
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
    outdir = HERE if len(sys.argv) < 2 else sys.argv[1]
    t0 = time.time()
    primes = primes_in(P_LO, P_HI)
    assert len(primes) == 257
    sets, cells = criterion_scan(primes)
    assert cells == 30 * 257 == 7710
    assert sets == PRED_SETS, ("per-order exception sets mismatch", {A: (sets[A], PRED_SETS[A]) for A in ORDERS if sets[A] != PRED_SETS[A]})
    exc_cells = [(A, p) for A in ORDERS for p in sets[A]]
    exc_primes = sorted(set(p for A, p in exc_cells))
    clean = [p for p in primes if p not in set(exc_primes)]
    assert len(exc_cells) == 135 and len(exc_primes) == 101 and len(clean) == 156
    dmap = {(A, p): E.ord_mod(p, A) for A, p in exc_cells}
    non_split = sorted([A, p, dmap[(A, p)]] for A, p in exc_cells if dmap[(A, p)] > 1)
    assert [tuple(x) for x in non_split] == sorted(PRED_NONSPLIT), "non-split cell prediction mismatch"
    split_count = sum(1 for A, p in exc_cells if dmap[(A, p)] == 1)
    assert split_count == 110
    # certified field moduli for unique (p,d) with d>1
    moduli = {}
    for (A, p) in exc_cells:
        d = dmap[(A, p)]
        key = (p, d)
        if d > 1 and key not in moduli:
            h = E.find_irreducible(d, p)
            assert len(h) == d + 1 and h[-1] == 1 and E.is_irreducible(h, p), ("modulus", p, d, h)
            moduli[key] = h
    assert len(moduli) == 24, len(moduli)
    # split-witness / ord tables for all 101 exception primes
    split_table = {}
    counter_primes = []; counter_cells = []; no_div_primes = []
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
            counter_primes.append(p)
            counter_cells.extend([[A, p] for A in orders])
        if not divs:
            no_div_primes.append(p)
    assert counter_primes == [239, 251, 283, 353, 419, 431, 647, 883, 1597, 1601], counter_primes
    counter_cells.sort()
    assert no_div_primes == [239, 251, 283, 353, 419, 431, 647], no_div_primes
    holds_primes = len(exc_primes) - len(counter_primes)
    holds_cells = len(exc_cells) - len(counter_cells)
    # close3 / field / root / exact resultant census for all 135 exception cells
    entries = []
    total_c3 = total_univ = total_extra = 0
    cells_univ = 0
    extra_hist = Counter(); c3_hist = Counter(); vp_hist = Counter(); gd_hist = Counter()
    law_bad = []; over_pairs = []; frob_ok = 0
    for (A, p) in sorted(exc_cells, key=lambda x: (x[0], x[1])):
        d = dmap[(A, p)]
        h = moduli.get((p, d)) if d > 1 else None
        g = E.find_root(A, p, h)
        assert E.exact_order(g, A, h, p), ("root", A, p, d)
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
        minus_one = (p - 1,)
        assert (minus_one in set(mu_t)) == (A % 2 == 0), ("-1", A, p)
        c2 = 1 if A % 2 == 0 else 0
        if c2:
            assert mu[A // 2] == [p - 1] and E.fadd([1], mu[A // 2], p) == [0]
        c3 = sorted(E.close3_fast(mu, h, p))
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
        univ_list = sorted(universal)
        if universal:
            cells_univ += 1
            assert universal.issubset(set(c3)), ("universal missing", A, p)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(extra) >= 1 and len(c3) == len(extra) + len(univ_list)
        total_c3 += len(c3); total_univ += len(univ_list); total_extra += len(extra)
        extra_hist[len(extra)] += 1; c3_hist[len(c3)] += 1
        # exact integer resultants, v_p and gcd degrees
        res_tab = E.resultants_table(A, extra)
        pairs = []; cell_vps = []; cell_gds = []
        for (a, b) in extra:
            r = res_tab[(a, b)]
            assert r != 0, ("zero resultant non-universal", A, p, a, b)
            v = E.vp(r, p); gd = E.gcd_degree(A, p, a, b)
            vp_hist[v] += 1; gd_hist[gd] += 1
            cell_vps.append(v); cell_gds.append(gd)
            if v != gd:
                law_bad.append([A, p, a, b, str(r), v, gd])
            if v > gd:
                over_pairs.append([A, p, a, b, str(r), v, gd])
            pairs.append([a, b, str(r), v, gd])
        # Frobenius closure of the actual extra set (p coprime to A)
        eset = set(extra)
        assert set(((p * a) % A, (p * b) % A) for a, b in eset) == eset, ("frobenius", A, p)
        frob_ok += 1
        entries.append({"A": A, "p": p, "d": d, "g": [int(x) for x in g], "c2": c2, "c3": len(c3),
                        "universal_pairs": [list(x) for x in univ_list], "extra_count": len(extra),
                        "max_vp": max(cell_vps), "max_gcd_degree": max(cell_gds), "pairs": pairs})
    assert len(entries) == 135 and total_c3 == 1265 and total_univ == 110 and total_extra == 1155
    assert cells_univ == 55 and frob_ok == 135
    assert all(mu_ok for mu_ok in [True])
    # scalar counts histograms
    factor_deg_hist = Counter(dmap[(A, p)] for A, p in exc_cells)
    # per-order bitrows over all cells (1 = exception, 0 = clean), aligned to primes list
    bitrows = {}
    for A in ORDERS:
        s = set(sets[A])
        bitrows[str(A)] = "".join("1" if p in s else "0" for p in primes)
    assert all(len(v) == 257 for v in bitrows.values())
    assert sum(v.count("1") for v in bitrows.values()) == 135
    atlas = {
        "schema": "ecdlp.t2151.atlas/1", "A_range": [A_MIN, A_MAX], "p_range": [P_LO, P_HI],
        "orders": ORDERS, "primes": primes, "cells": cells,
        "scan_bitrows": bitrows, "exception_sets_by_A": {str(A): sets[A] for A in ORDERS},
        "exception_primes": exc_primes, "clean_controls": clean,
        "non_split_cells": non_split, "factor_degree_hist": {str(k): factor_deg_hist[k] for k in sorted(factor_deg_hist)},
        "field_moduli": {str(p) + "," + str(d): h for (p, d), h in sorted(moduli.items())},
        "split_witness": split_table,
        "split_claim_summary": {
            "claim": "every one of the 101 exception primes has at least one split witness exception order A in [51,80] with A | (p-1)",
            "holds": False, "holds_primes": holds_primes, "holds_cells": holds_cells,
            "counterexample_primes": counter_primes, "counterexample_cells": counter_cells,
            "no_divisor_51_80_primes": no_div_primes,
        },
    }
    with open(os.path.join(outdir, "atlas_t2151.json"), "w", encoding="utf-8") as fh:
        json.dump(atlas, fh, separators=(",", ":"), sort_keys=True)
    with open(os.path.join(outdir, "exceptions_t2151.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2151.exceptions/1",
                   "note": "d=ord_A(p); g explicit primitive A-th root in F_{p^d} (modulus field_moduli[p,d] for d>1; F_p for d=1); pairs [a,b,exact_resultant_string,v_p,deg_gcd]; universal zero-resultant pairs listed separately; max_vp/max_gcd_degree over extra pairs only",
                   "entries": entries}, fh, separators=(",", ":"), sort_keys=True)
    result = {
        "ok": True, "A_min": A_MIN, "A_max": A_MAX, "p_range": [P_LO, P_HI], "orders": len(ORDERS),
        "primes": len(primes), "cells": cells,
        "exception_orders_count": sum(1 for A in ORDERS if sets[A]),
        "exception_cells": len(entries), "exception_primes_count": len(exc_primes),
        "clean_controls_count": len(clean),
        "exception_sets_by_A": {str(A): sets[A] for A in ORDERS if sets[A]},
        "clean_controls_sha256": hashlib.sha256(json.dumps(clean, separators=(",", ":")).encode()).hexdigest(),
        "non_split_cells_count": len(non_split), "split_cells_count": split_count,
        "factor_degree_hist": {str(k): factor_deg_hist[k] for k in sorted(factor_deg_hist)},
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
    with open(os.path.join(outdir, "results_t2151.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
    print("T-2151 producer: %d cells, %d exception cells/%d orders/%d primes/%d clean, d>1 %d (hist %s), c3 %d=%d univ+%d extra, law %d/%d vp %s gd %s over %d; split claim holds %d primes/%d cells, counterexamples %s; %.2fs"
          % (cells, len(entries), sum(1 for A in ORDERS if sets[A]), len(exc_primes), len(clean), len(non_split),
             dict(sorted(factor_deg_hist.items())), total_c3, total_univ, total_extra, total_extra - len(law_bad), total_extra,
             dict(sorted(vp_hist.items())), dict(sorted(gd_hist.items())), len(over_pairs), holds_primes, holds_cells,
             counter_primes, time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
