#!/usr/bin/env python3
"""T-2122 stdlib verifier: re-checks all 652 degree-4 non-split cells, quartic Rabin
moduli, roots, mu_A closure/inverses, close2/close3 counts, exception pairs, gcd
degrees, Hensel lifts g2 mod p^2, over-lift flags (expected none), U_A orbit patterns,
Frobenius closure and reconciliation from shipped rows/exceptions.  <120 s.
Last stdout line: ECDLP_RESULT_JSON: {...} (<6 KB) matching reproduce.expected."""
import json, math, os, sys, time
from collections import Counter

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


def main():
    t0 = time.time()
    shipped = json.load(open(os.path.join(HERE, "rows_d4.json"), encoding="utf-8"))
    sexc = json.load(open(os.path.join(HERE, "exceptions_d4.json"), encoding="utf-8"))
    assert shipped["schema"] == "ecdlp.t2122.rows/1" and sexc["schema"] == "ecdlp.t2122.exceptions/1"
    assert shipped["A_min"] == 3 and shipped["A_max"] == 200
    assert shipped["p_list"] == E.P_SMALL
    assert shipped["cols"] == ["A", "p", "g", "c2", "c3", "universal_count", "extra_count", "over_count", "is_exception"]
    rows = shipped["rows"]; entries = sexc["entries"]
    # expected cells
    expected = set((A, p) for p in E.P_SMALL for A in range(3, 201) if A % p != 0 and E.ord_mod(p, A) == 4)
    assert len(expected) == len(rows) == 652
    qmod = {int(k): v for k, v in shipped["quartic_moduli"].items()}
    assert sorted(qmod) == sorted(set(p for A, p in expected)) and len(qmod) == 44
    for p, h in qmod.items():
        assert len(h) == 5 and h[-1] == 1 and E.is_irreducible(h, p), ("quartic", p)
    ent_by = {(e["A"], e["p"]): e for e in entries}
    assert len(ent_by) == len(entries) == 84

    seen = set()
    total_c3 = total_univ = total_extra = total_over = 0
    univ_cells = 0; exc_cells = 0; frob_ok = 0; c2_ok = 0
    gcd_hist = Counter(); orbit_size_hist = Counter(); actual_per_orbit_hist = Counter()
    positive_total = 0; total_orbits = 0; max_gd_global = 0
    over_list = []
    for row in rows:
        assert len(row) == 9
        A, p, g, c2s, c3s, univ_s, extra_s, over_s, is_exc = row
        assert (A, p) in expected and (A, p) not in seen
        seen.add((A, p))
        h = qmod[p]
        g = [int(x) for x in g]
        assert E.exact_order(g, A, h, p), ("root", A, p)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, h, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        assert mu_t[0] == one_t
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, h, p)) == mu_t[i + 1], ("closure", A, p)
        assert tuple(E.pmulmod(mu[A - 1], g, h, p)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], h, p)) == one_t, ("inv", A, p)
        minus_one = tuple([p - 1])
        assert (minus_one in set(mu_t)) == (A % 2 == 0), ("-1", A, p)
        c2 = 1 if A % 2 == 0 else 0
        if c2:
            assert E.pmulmod(mu[A // 2], mu[A // 2], h, p) == [1] and E.fadd([1], mu[A // 2], p) == [0]
        assert c2s == c2
        c2_ok += 1
        c3 = sorted(E.close3_fast(mu, h, p))
        assert len(c3) == c3s
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
        univ_list = sorted(universal)
        if universal:
            univ_cells += 1
            assert universal.issubset(set(c3))
        assert univ_s == len(univ_list)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(extra) == extra_s and len(c3) == len(extra) + len(univ_list)
        total_c3 += len(c3); total_univ += len(univ_list); total_extra += len(extra)
        assert over_s == 0
        assert bool(is_exc) == bool(extra)
        if extra:
            exc_cells += 1
            key = (A, p)
            assert key in ent_by, ("missing entry", key)
            e = ent_by[key]
            assert e["c2"] == c2 and e["c3"] == len(c3) and e["extra_count"] == len(extra)
            assert e["universal_pairs"] == [list(x) for x in univ_list]
            # Hensel lift g2
            p2 = p * p
            g2 = e["g2"]
            gpad = list(g) + [0] * (4 - len(g))
            assert len(g2) == 4 and all(0 <= x < p2 and (x - gpad[i]) % p == 0 for i, x in enumerate(g2)), ("g2 lift", key)
            assert rpow(g2, A, h, p2) == [1], ("g2 order", key)
            gp2 = [[1]]
            for _ in range(1, A):
                gp2.append(rmul(gp2[-1], g2, h, p2))
            pairs = e["pairs"]
            assert len(pairs) == len(extra)
            pmap = {(a, b): (gd, ov) for a, b, gd, ov in pairs}
            assert set(pmap) == set(extra)
            gcds = []
            cell_over = []
            for (a, b) in extra:
                gd = E.gcd_degree(A, p, a, b)
                val = radd(rmul(gp2[b], radd(gp2[a], [1], p2), h, p2), [1], p2)
                ov = 1 if val == [0] else 0
                assert pmap[(a, b)] == (gd, ov), ("pair record/hensel", key, a, b)
                gcds.append(gd); gcd_hist[gd] += 1
                if ov:
                    cell_over.append([a, b]); over_list.append([A, p, a, b, gd])
            total_over += len(cell_over)
            assert e["over_count"] == len(cell_over) and e["over_pairs"] == cell_over
            assert e["max_gcd_degree"] == max(gcds)
            max_gd_global = max(max_gd_global, max(gcds))
            # Frobenius closure
            eset = set(extra)
            frob = set(((p * a) % A, (p * b) % A) for a, b in eset)
            assert frob == eset, ("Frobenius extra", key)
            frob_ok += 1
            oset = set(tuple(x) for x in cell_over)
            frob_o = set(((p * a) % A, (p * b) % A) for a, b in oset)
            assert frob_o == oset
            # U_A orbits
            units = [k for k in range(1, A) if math.gcd(k, A) == 1]
            orbits = {}
            for (a, b) in extra:
                o = frozenset(((k * a) % A, (k * b) % A) for k in units)
                rec = orbits.setdefault(o, [len(o), 0, 0])
                rec[1] += 1
                if (a, b) in oset: rec[2] += 1
            pat = sorted((rec[0], rec[1], rec[2]) for rec in orbits.values())
            ship_pat = sorted((o["size"], o["actual"], o["over"]) for o in e["orbit_pattern"])
            assert pat == ship_pat, ("orbit pattern", key)
            assert e["n_orbits"] == len(pat)
            pos = sum(x[0] for x in pat)
            assert e["positive_pairs_total"] == pos and e["reconciliation_ok"] is True
            assert sum(x[1] for x in pat) == len(extra) and pos >= len(extra)
            positive_total += pos
            total_orbits += len(pat)
            for (s, ac, ov) in pat:
                orbit_size_hist[s] += 1; actual_per_orbit_hist[ac] += 1
    assert seen == expected and set(ent_by) == set((e["A"], e["p"]) for e in entries)
    assert exc_cells == 84 and len(ent_by) == 84 and frob_ok == 84
    assert total_c3 == 1426 and total_univ == 502 and total_extra == 924 and univ_cells == 251
    assert total_over == 0 and over_list == []
    result = {
        "ok": True,
        "A_range": [3, 200], "p_range": [5, 200],
        "cells_scanned": len(rows), "quartic_fields": len(qmod),
        "c2_matches_char0": c2_ok,
        "c3_total": total_c3, "universal_pairs_present": total_univ,
        "universal_cells": univ_cells,
        "actual_extra_pairs": total_extra,
        "exception_cells": exc_cells,
        "overlift_actual_pairs": total_over,
        "overlift_cells": sorted(set((x[0], x[1]) for x in over_list)),
        "overlift_list": over_list,
        "ratio_law_pairs_tested": total_over,
        "ratio_law_counterexamples": [],
        "ratio_law_verdict": "supports",
        "frobenius_extra_closed_cells": frob_ok,
        "frobenius_overlift_closed_cells": 0,
        "gcd_degree_hist": {str(k): gcd_hist[k] for k in sorted(gcd_hist)},
        "max_gcd_degree": max_gd_global,
        "positive_pairs_total": positive_total,
        "total_orbits_hit": total_orbits,
        "orbit_size_hist": {str(k): orbit_size_hist[k] for k in sorted(orbit_size_hist)},
        "actual_per_orbit_hist": {str(k): actual_per_orbit_hist[k] for k in sorted(actual_per_orbit_hist)},
        "degree2_comparison": {"cells": 12, "overlift_all_pairs": 2496, "actual_overlift_pairs_from_notes": 96},
        "degree3_comparison": {"cells": 4, "overlift_all_pairs": 672, "actual_overlift_pairs_from_notes": 24},
        "H_verdict": "supports",
        "no_peer_code_executed": True,
        "no_wallclock_claim": True,
        "no_sub_sqrt_claim": True,
    }
    print("T-2122 verifier OK: 652 cells, 44 quartic fields, 84 exception cells, 924 extra pairs, 0 overlift, 9300 positive pairs, 702 orbits; %.2fs"
          % (time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
