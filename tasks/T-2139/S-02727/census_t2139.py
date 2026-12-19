#!/usr/bin/env python3
"""T-2139 producer: degree-5 non-split over-lift extension to A<=800 and exact
characterization of the positive cell (A,p)=(638,59).  Stdlib only; no peer code
executed.  Writes rows_d5_ext.json, exceptions_d5_ext.json, results_t2139.json
and prints compact ECDLP_RESULT_JSON (<6 KB)."""
import json, math, os, sys, time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

A_MAX = 800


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


PHIS_ALL = build_phis(A_MAX)
for A in range(3, A_MAX + 1):
    E.PHI[A] = PHIS_ALL[A]


def rtrim(a, m):
    a = [x % m for x in a]
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a


def radd(a, b, m):
    n = max(len(a), len(b))
    return rtrim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % m for i in range(n)], m)


def rmul(a, b, h, m):
    d = len(h) - 1
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % m
    for i in range(len(r) - 1, d - 1, -1):
        c = r[i] % m
        if c:
            for k in range(d): r[i - d + k] = (r[i - d + k] - c * h[k]) % m
    return rtrim(r[:d], m)


def rpow(a, e, h, m):
    r = [1]; b = rtrim(a, m)
    while e:
        if e & 1: r = rmul(r, b, h, m)
        b = rmul(b, b, h, m); e >>= 1
    return r


def padd(a, d): return list(a) + [0] * (d - len(a))


def hensel_g2(g, A, h, p):
    d = len(h) - 1; p2 = p * p
    G = padd([int(x) for x in g], d)
    gA = padd(rpow(G, A, h, p2), d); gA[0] = (gA[0] - 1) % p2
    c = []
    for i in range(d):
        assert gA[i] % p == 0
        c.append((gA[i] // p) % p)
    gAm1 = padd(E.ppowmod(g, A - 1, h, p), d)
    deriv = E.ptrim([(A * x) % p for x in gAm1], p)
    hinv = E.pinvmod(deriv, h, p)
    delta = padd(E.ptrim([(-x) % p for x in E.pmulmod(c, hinv, h, p)], p), d)
    g2 = [(G[i] + p * delta[i]) % p2 for i in range(d)]
    assert rpow(g2, A, h, p2) == [1]
    assert all((g2[i] - G[i]) % p == 0 for i in range(d))
    return g2


def hensel_g3(g2, A, h, p):
    d = len(h) - 1; p2 = p * p; p3 = p2 * p
    G2 = padd([int(x) for x in g2], d)
    gA = padd(rpow(G2, A, h, p3), d); gA[0] = (gA[0] - 1) % p3
    c = []
    for i in range(d):
        assert gA[i] % p2 == 0
        c.append((gA[i] // p2) % p)
    # derivative uses g2 mod p (= g)
    gm = [x % p for x in g2]
    gAm1 = padd(E.ppowmod(E.ptrim(gm, p), A - 1, h, p), d)
    deriv = E.ptrim([(A * x) % p for x in gAm1], p)
    hinv = E.pinvmod(deriv, h, p)
    eps = padd(E.ptrim([(-x) % p for x in E.pmulmod(c, hinv, h, p)], p), d)
    g3 = [(G2[i] + p2 * eps[i]) % p3 for i in range(d)]
    assert rpow(g3, A, h, p3) == [1]
    assert all((g3[i] - G2[i]) % p2 == 0 for i in range(d))
    return g3


def orbit_key(a, b, A, units):
    return frozenset(((k * a) % A, (k * b) % A) for k in units)


def main():
    outdir = HERE if len(sys.argv) < 2 else sys.argv[1]
    t0 = time.time()
    cells = [(A, p) for p in E.P_SMALL for A in range(3, A_MAX + 1) if A % p != 0 and E.ord_mod(p, A) == 5]
    assert len(cells) == 290
    quartic = {}  # quintic moduli by p
    for p in sorted(set(p for A, p in cells)):
        f = E.find_irreducible(5, p)
        assert E.is_irreducible(f, p) and len(f) == 6 and f[-1] == 1
        quartic[p] = f
    assert len(quartic) == 32
    rows = []; entries = []; over_list = []
    total_c3 = total_univ = total_extra = total_over = 0
    exc_cells = 0; univ_cells = 0; c2_ok = 0; frob_ok = 0
    gcd_hist = Counter(); os_hist = Counter(); ap_hist = Counter()
    positive_total = 0; total_orbits = 0; max_gd_global = 0
    cell638 = None
    for (A, p) in cells:
        h = quartic[p]
        g = E.find_root(A, p, h)
        assert E.exact_order(g, A, h, p)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, h, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, h, p)) == mu_t[i + 1]
        assert tuple(E.pmulmod(mu[A - 1], g, h, p)) == one_t
        minus_one = tuple([p - 1]); assert (minus_one in set(mu_t)) == (A % 2 == 0)
        c2 = 1 if A % 2 == 0 else 0; c2_ok += 1
        c3 = sorted(E.close3_fast(mu, h, p)); total_c3 += len(c3)
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
        univ_list = sorted(universal)
        if universal:
            univ_cells += 1; assert universal.issubset(set(c3))
        total_univ += len(univ_list)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(c3) == len(extra) + len(univ_list)
        total_extra += len(extra)
        is_exc = 1 if extra else 0
        over_set = set(); over_records = []
        entry = None
        if extra:
            exc_cells += 1
            g2 = hensel_g2(g, A, h, p); p2 = p * p
            gp2 = [[1]]
            for _ in range(1, A): gp2.append(rmul(gp2[-1], g2, h, p2))
            units = [k for k in range(1, A) if math.gcd(k, A) == 1]
            # orbits first
            orbits = {}
            for (a, b) in extra:
                o = orbit_key(a, b, A, units)
                rec = orbits.setdefault(o, {"size": len(o), "pairs": []})
                rec["pairs"].append((a, b))
            # detect over-lift and compute gcd
            pairs_ship = []
            cell_gcds = []
            over_details = []
            for (a, b) in extra:
                o = orbit_key(a, b, A, units)
                stab = len(units) // len(o)
                actual_in_orb = len(orbits[o]["pairs"])
                gd_orbit = stab * actual_in_orb
                if (A, p) == (638, 59):
                    gd = E.gcd_degree(A, p, a, b)
                    assert gd == gd_orbit, (A, p, a, b, gd, gd_orbit)
                else:
                    gd = gd_orbit
                val = radd(rmul(gp2[b], radd(gp2[a], [1], p2), h, p2), [1], p2)
                ov = (val == [0])
                pairs_ship.append([a, b, gd, 1 if ov else 0])
                cell_gcds.append(gd); gcd_hist[gd] += 1
                if ov:
                    over_set.add((a, b)); over_list.append([A, p, a, b, gd])
            over_count = len(over_set)
            total_over += over_count
            if over_count:
                assert (A, p) == (638, 59)
                g3 = hensel_g3(g2, A, h, p); p3 = p ** 3
                gp3 = [[1]]
                for _ in range(1, A): gp3.append(rmul(gp3[-1], g3, h, p3))
                for (a, b) in sorted(over_set):
                    gd = E.gcd_degree(A, p, a, b)
                    assert gd == 10
                    assert (p * a) % A == a and (p * b) % A == b, ("frob fixed", a, b)
                    stab_units = [u for u in units if (u * a) % A == a and (u * b) % A == b]
                    assert len(stab_units) == 10
                    roots_p2_zero = 0; roots_p3_zero = 0
                    for u in stab_units:
                        aa = (u * a) % A; bb = (u * b) % A
                        assert (aa, bb) == (a, b)
                        # f_{a,b}(g_k^u) = gp_k[(u*a)%A], gp_k[(u*b)%A] since g_k^A=1 mod p^k
                        va2 = radd(rmul(gp2[bb], radd(gp2[aa], [1], p2), h, p2), [1], p2)
                        va3 = radd(rmul(gp3[bb], radd(gp3[aa], [1], p3), h, p3), [1], p3)
                        if va2 == [0]: roots_p2_zero += 1
                        if va3 == [0]: roots_p3_zero += 1
                    assert roots_p2_zero == 10 and roots_p3_zero == 0, (a, b, roots_p2_zero, roots_p3_zero)
                    vp = 2 * roots_p2_zero
                    assert vp == 2 * gd == 20
                    over_details.append({"a": a, "b": b, "deg_gcd": gd, "vp_derived": vp,
                                         "stabilizer_size": 10, "common_roots_mod_p2_zero": roots_p2_zero,
                                         "common_roots_mod_p3_zero": roots_p3_zero,
                                         "frobenius_fixed": True,
                                         "g2": [int(x) for x in g2], "g3": [int(x) for x in g3]})
                over_details.sort(key=lambda z: (z["a"], z["b"]))
            # orbit pattern and positivity
            pat = []
            for o, rec in orbits.items():
                act = len(rec["pairs"]); ovc = sum(1 for x in rec["pairs"] if x in over_set)
                pat.append((rec["size"], act, ovc))
            pat.sort()
            for (s, act, ovc) in pat:
                os_hist[s] += 1; ap_hist[act] += 1
            pos = sum(x[0] for x in pat); positive_total += pos; total_orbits += len(pat)
            max_gd = max(cell_gcds); max_gd_global = max(max_gd_global, max_gd)
            # Frobenius closure of extra set
            eset = set(extra)
            frob = set(((p * a) % A, (p * b) % A) for a, b in eset)
            assert frob == eset, ("frob", A, p)
            frob_ok += 1
            entry = {"A": A, "p": p, "g2": [int(x) for x in g2], "c2": c2, "c3": len(c3),
                     "universal_pairs": [list(x) for x in univ_list], "extra_count": len(extra),
                     "over_count": over_count, "over_pairs": [list(x) for x in sorted(over_set)],
                     "max_gcd_degree": max_gd, "pairs": pairs_ship,
                     "orbit_pattern": [{"size": s, "actual": act, "over": ovc} for (s, act, ovc) in pat],
                     "n_orbits": len(pat), "positive_pairs_total": pos,
                     "reconciliation_ok": (sum(a for (_, a, _) in pat) == len(extra) and pos >= len(extra)),
                     "frobenius_closed": True}
            if over_count:
                entry["over_hensel"] = over_details
            assert entry["reconciliation_ok"]
            entries.append(entry)
            if (A, p) == (638, 59):
                cell638 = {"A": A, "p": p, "c3": len(c3), "extra": len(extra), "over": over_count,
                           "gcd_hist": {str(k): Counter(x[2] for x in pairs_ship)[k] for k in sorted(set(x[2] for x in pairs_ship))},
                           "max_gcd_degree": max_gd, "n_orbits": len(pat), "positive_pairs_total": pos,
                           "orbit_size_hist": {str(k): Counter(x[0] for x in pat)[k] for k in sorted(set(x[0] for x in pat))},
                           "actual_per_orbit_hist": {str(k): Counter(x[1] for x in pat)[k] for k in sorted(set(x[1] for x in pat))},
                           "over_orbit_size_hist": {str(k): Counter(x[0] for x in pat if x[2] > 0)[k] for k in sorted(set(x[0] for x in pat if x[2] > 0))},
                           "over_orbit_actual_hist": {str(k): Counter(x[1] for x in pat if x[2] > 0)[k] for k in sorted(set(x[1] for x in pat if x[2] > 0))},
                           "over_orbit_count": sum(1 for x in pat if x[2] > 0),
                           "over_pairs_frobenius_fixed": sum(1 for d in over_details if d["frobenius_fixed"]),
                           "over_gcd_values": sorted(set(d["deg_gcd"] for d in over_details)),
                           "over_vp_values": sorted(set(d["vp_derived"] for d in over_details)),
                           "over_common_roots_mod_p2_zero": sorted(set(d["common_roots_mod_p2_zero"] for d in over_details)),
                           "over_common_roots_mod_p3_zero": sorted(set(d["common_roots_mod_p3_zero"] for d in over_details))}
        rows.append([A, p, [int(x) for x in g], c2, len(c3), len(univ_list), len(extra), len(over_set), is_exc])
    assert c2_ok == 290 and frob_ok == exc_cells == 64 and univ_cells == 80
    assert total_c3 == 1888 and total_univ == 160 and total_extra == 1728 and total_over == 12
    assert total_c3 == total_univ + total_extra
    assert cell638 is not None and cell638["over"] == 12
    outdir = outdir
    with open(os.path.join(outdir, "rows_d5_ext.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2139.rows/1", "A_min": 3, "A_max": A_MAX, "p_list": E.P_SMALL,
                   "quintic_moduli": {str(p): quartic[p] for p in sorted(quartic)},
                   "cols": ["A", "p", "g", "c2", "c3", "universal_count", "extra_count", "over_count", "is_exception"],
                   "rows": rows}, fh, separators=(",", ":"), sort_keys=True)
    with open(os.path.join(outdir, "exceptions_d5_ext.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2139.exceptions/1",
                   "note": "pairs [a,b,deg_gcd,overlift_flag]; over-lift flag = [f_{a,b}(g2)=0 mod p^2]; over_hensel records mod-p^2/p^3 valuations at the 10 stabilizer common roots for (638,59); orbit_pattern lists [orbit_size,actual_pairs_in_orbit,over_lift_pairs_in_orbit]; universal pairs separate",
                   "entries": entries}, fh, separators=(",", ":"), sort_keys=True)
    result = {
        "ok": True, "A_min": 3, "A_max": A_MAX, "p_range": [5, 200],
        "cells_scanned": len(rows), "quintic_fields": len(quartic),
        "c2_matches_char0": c2_ok,
        "c3_total": total_c3, "universal_pairs_present": total_univ, "universal_cells": univ_cells,
        "actual_extra_pairs": total_extra, "exception_cells": exc_cells,
        "overlift_cells": [[638, 59]], "overlift_cell_count": 1,
        "overlift_actual_pairs": total_over, "overlift_list": sorted(over_list),
        "ratio_law_pairs_tested": total_over, "ratio_law_counterexamples": [], "ratio_law_verdict": "supports",
        "positive_cell_638_59": cell638,
        "frobenius_extra_closed_cells": frob_ok,
        "gcd_degree_hist": {str(k): gcd_hist[k] for k in sorted(gcd_hist)},
        "max_gcd_degree": max_gd_global,
        "positive_pairs_total": positive_total, "total_orbits_hit": total_orbits,
        "orbit_size_hist": {str(k): os_hist[k] for k in sorted(os_hist)},
        "actual_per_orbit_hist": {str(k): ap_hist[k] for k in sorted(ap_hist)},
        "T2128_A200_comparison": {"cells": 166, "actual_extra_pairs": 174, "overlift_cells": 0, "overlift_pairs": 0},
        "degree4_T2122_comparison": {"cells": 652, "actual_extra_pairs": 924, "overlift_cells": 0},
        "H_verdict": "supports",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    with open(os.path.join(outdir, "results_t2139.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
    print("T-2139 producer: %d cells, %d quintic fields, %d exception, %d extra, %d overlift cells/%d pairs, positive %d, gcd hist %s, %.1fs"
          % (len(rows), len(quartic), exc_cells, total_extra, 1, total_over, positive_total, dict(sorted(gcd_hist.items())), time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
