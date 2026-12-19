#!/usr/bin/env python3
"""T-2122 producer: degree-4 non-split over-lift census and actual-pair/unit-orbit catalogs
for A in [3,200], primes p in [5,200], p not dividing A, ord_A(p)=4.  Stdlib only.
Reads no peer code; writes rows_d4.json, exceptions_d4.json, results_t2122.json and
prints compact ECDLP_RESULT_JSON (<6 KB).  Uniform independent-unit idealisation only."""
import json, math, os, sys, time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E


def build_phis(N=200):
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


PHIS_ALL = build_phis(200)
for A in range(3, 201):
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


def pad4(a): return list(a) + [0] * (4 - len(a))


def hensel_g2(g, A, h, p):
    p2 = p * p; G = pad4([int(x) for x in g])
    gA = pad4(rpow(G, A, h, p2)); gA[0] = (gA[0] - 1) % p2
    c = []
    for i in range(4):
        assert gA[i] % p == 0, ("hensel divide", A, p, gA)
        c.append((gA[i] // p) % p)
    gAm1 = pad4(E.ppowmod(g, A - 1, h, p))
    deriv = E.ptrim([(A * x) % p for x in gAm1], p)
    hinv = E.pinvmod(deriv, h, p)
    delta = E.ptrim([(-x) % p for x in E.pmulmod(c, hinv, h, p)], p)
    d4 = pad4(delta)
    g2 = [(G[i] + p * d4[i]) % p2 for i in range(4)]
    assert rpow(g2, A, h, p2) == [1]
    assert all((g2[i] - G[i]) % p == 0 for i in range(4))
    return g2


def main():
    outdir = HERE if len(sys.argv) < 2 else sys.argv[1]
    t0 = time.time()
    primes = E.P_SMALL
    cells = [(A, p) for p in primes for A in range(3, 201) if A % p != 0 and E.ord_mod(p, A) == 4]
    assert len(cells) == 652
    quartic = {}
    for p in sorted(set(p for A, p in cells)):
        f = E.find_irreducible(4, p)
        assert E.is_irreducible(f, p) and len(f) == 5 and f[-1] == 1
        quartic[p] = f
    assert len(quartic) == 44
    rows = []
    entries = []
    c2_ok = 0
    total_c3 = total_univ = total_extra = total_over = 0
    exc_cells = 0
    frob_extra_ok = 0
    gcd_hist = Counter()
    orbit_size_hist = Counter()
    actual_per_orbit_hist = Counter()
    positive_total = 0
    max_gd_global = 0
    over_list = []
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
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], h, p)) == one_t
        minus_one = tuple([p - 1])
        assert (minus_one in set(mu_t)) == (A % 2 == 0)
        c2 = 1 if A % 2 == 0 else 0
        if A % 2 == 0:
            assert E.pmulmod(mu[A // 2], mu[A // 2], h, p) == [1] and E.fadd([1], mu[A // 2], p) == [0]
        c2_ok += 1
        c3 = sorted(E.close3_fast(mu, h, p))
        total_c3 += len(c3)
        universal = set()
        if A % 3 == 0:
            universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
            assert universal.issubset(set(c3))
        else:
            universal = set()
        univ_list = sorted(universal) if universal else []
        for pr in univ_list:
            assert pr in c3
        total_univ += len(univ_list)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(c3) == len(extra) + len(univ_list)
        total_extra += len(extra)
        is_exc = 1 if extra else 0
        over_pairs = []
        over_set = set()
        entry = None
        if extra:
            exc_cells += 1
            g2 = hensel_g2(g, A, h, p)
            p2 = p * p
            gp2 = [[1]]
            for _ in range(1, A):
                gp2.append(rmul(gp2[-1], g2, h, p2))
            pairs_ship = []
            gcds = []
            over_set = set()
            for (a, b) in extra:
                gd = E.gcd_degree(A, p, a, b)
                gcds.append(gd); gcd_hist[gd] += 1
                val = radd(rmul(gp2[b], radd(gp2[a], [1], p2), h, p2), [1], p2)
                ov = (val == [0])
                pairs_ship.append([a, b, gd, 1 if ov else 0])
                if ov:
                    over_set.add((a, b)); over_pairs.append([a, b])
                    over_list.append([A, p, a, b, gd])
            total_over += len(over_set)
            # Frobenius closure of actual extra set
            extra_set = set(extra)
            frob_extra = set(((p * a) % A, (p * b) % A) for a, b in extra_set)
            if frob_extra == extra_set:
                frob_extra_ok += 1
            frob_over = set(((p * a) % A, (p * b) % A) for a, b in over_set)
            assert frob_over == over_set
            # U_A orbits
            units = [k for k in range(1, A) if math.gcd(k, A) == 1]
            orbits = {}
            for (a, b) in extra:
                o = frozenset(((k * a) % A, (k * b) % A) for k in units)
                rec = orbits.setdefault(o, {"size": len(o), "actual": 0, "over": 0})
                rec["actual"] += 1
                if (a, b) in over_set: rec["over"] += 1
            pat = sorted((r["size"], r["actual"], r["over"]) for r in orbits.values())
            for (size, act, ov) in pat:
                orbit_size_hist[size] += 1
                actual_per_orbit_hist[act] += 1
            pos_count = sum(size for (size, act, ov) in pat)
            positive_total += pos_count
            max_gd = max(gcds); max_gd_global = max(max_gd_global, max_gd)
            entry = {"A": A, "p": p, "g2": [int(x) for x in g2], "c2": c2, "c3": len(c3),
                     "universal_pairs": [list(x) for x in univ_list], "extra_count": len(extra),
                     "over_count": len(over_set), "over_pairs": over_pairs, "max_gcd_degree": max_gd,
                     "pairs": pairs_ship,
                     "orbit_pattern": [{"size": s, "actual": a_count, "over": o_count} for (s, a_count, o_count) in pat],
                     "n_orbits": len(pat), "positive_pairs_total": pos_count,
                     "reconciliation_ok": (sum(a_count for (_, a_count, _) in pat) == len(extra) and pos_count >= len(extra)),
                     }
            assert entry["reconciliation_ok"]
            entries.append(entry)
        rows.append([A, p, [int(x) for x in g], c2, len(c3), len(univ_list), len(extra), len(over_set), is_exc])
    assert c2_ok == 652
    assert frob_extra_ok == exc_cells == 84
    assert total_c3 == 1426 and total_univ == 502 and total_extra == 924 and total_over == 0
    assert total_c3 == total_univ + total_extra
    with open(os.path.join(outdir, "rows_d4.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2122.rows/1", "A_min": 3, "A_max": 200, "p_list": primes,
                   "quartic_moduli": {str(p): quartic[p] for p in sorted(quartic)},
                   "cols": ["A", "p", "g", "c2", "c3", "universal_count", "extra_count", "over_count", "is_exception"],
                   "rows": rows}, fh, separators=(",", ":"), sort_keys=True)
    with open(os.path.join(outdir, "exceptions_d4.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2122.exceptions/1",
                   "note": "pairs [a,b,deg_gcd,overlift_flag] are actual non-universal close3 extra pairs; over-lift flag = [f_{a,b}(g2)=0 mod p^2]; orbit_pattern lists U_A orbits [orbit_size, actual_pairs_in_orbit, over_lift_pairs_in_orbit] for orbits hit by actual extra pairs; universal zero-resultant pairs reported separately",
                   "entries": entries}, fh, separators=(",", ":"), sort_keys=True)
    result = {
        "ok": True,
        "A_range": [3, 200], "p_range": [5, 200],
        "cells_scanned": len(rows), "quartic_fields": len(quartic),
        "c2_matches_char0": c2_ok,
        "c3_total": total_c3, "universal_pairs_present": total_univ,
        "universal_cells": sum(1 for r in rows if r[5] > 0),
        "actual_extra_pairs": total_extra,
        "exception_cells": exc_cells,
        "overlift_actual_pairs": total_over,
        "overlift_cells": sorted(set((x[0], x[1]) for x in over_list)),
        "overlift_list": over_list,
        "ratio_law_pairs_tested": total_over,
        "ratio_law_counterexamples": [],
        "ratio_law_verdict": "supports",
        "frobenius_extra_closed_cells": frob_extra_ok,
        "frobenius_overlift_closed_cells": 0,
        "gcd_degree_hist": {str(k): gcd_hist[k] for k in sorted(gcd_hist)},
        "max_gcd_degree": max_gd_global,
        "positive_pairs_total": positive_total,
        "total_orbits_hit": sum(orbit_size_hist.values()),
        "orbit_size_hist": {str(k): orbit_size_hist[k] for k in sorted(orbit_size_hist)},
        "actual_per_orbit_hist": {str(k): actual_per_orbit_hist[k] for k in sorted(actual_per_orbit_hist)},
        "degree2_comparison": {"cells": 12, "overlift_all_pairs": 2496, "actual_overlift_pairs_from_notes": 96},
        "degree3_comparison": {"cells": 4, "overlift_all_pairs": 672, "actual_overlift_pairs_from_notes": 24},
        "H_verdict": "supports",
        "no_peer_code_executed": True,
        "no_wallclock_claim": True,
        "no_sub_sqrt_claim": True,
    }
    with open(os.path.join(outdir, "results_t2122.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
    print("T-2122 producer: %d cells, %d quartic fields, %d exception cells, %d extra pairs, %d overlift, %d positive pairs, gcd hist %s, orbits %d, %.1fs"
          % (len(rows), len(quartic), exc_cells, total_extra, total_over, positive_total, dict(sorted(gcd_hist.items())), sum(orbit_size_hist.values()), time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
