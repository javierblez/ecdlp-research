#!/usr/bin/env python3
"""T-2139 stdlib verifier: re-checks all 290 degree-5 non-split cells for A<=800,
quintic Rabin moduli, roots, mu_A, counts, gcd degrees (orbit-stabilizer formula plus
exact polynomial gcd on (638,59)), Hensel lifts g2/g3, over-lift flags and local
valuations at the 10 stabilizer common roots of the 12 over-lift pairs, U_A orbit
patterns, Frobenius closure and reconciliation.  <120 s.  Last stdout line:
ECDLP_RESULT_JSON: {...} (<6 KB) matching reproduce.expected."""
import json, math, os, sys, time
from collections import Counter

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
    return g2


def hensel_g3(g2, A, h, p):
    d = len(h) - 1; p2 = p * p; p3 = p2 * p
    G2 = padd([int(x) for x in g2], d)
    gA = padd(rpow(G2, A, h, p3), d); gA[0] = (gA[0] - 1) % p3
    c = []
    for i in range(d):
        assert gA[i] % p2 == 0
        c.append((gA[i] // p2) % p)
    gm = E.ptrim([x % p for x in g2], p)
    gAm1 = padd(E.ppowmod(gm, A - 1, h, p), d)
    deriv = E.ptrim([(A * x) % p for x in gAm1], p)
    hinv = E.pinvmod(deriv, h, p)
    eps = padd(E.ptrim([(-x) % p for x in E.pmulmod(c, hinv, h, p)], p), d)
    g3 = [(G2[i] + p2 * eps[i]) % p3 for i in range(d)]
    assert rpow(g3, A, h, p3) == [1]
    return g3


def orbit_key(a, b, A, units):
    return frozenset(((k * a) % A, (k * b) % A) for k in units)


def main():
    t0 = time.time()
    shipped = json.load(open(os.path.join(HERE, "rows_d5_ext.json"), encoding="utf-8"))
    sexc = json.load(open(os.path.join(HERE, "exceptions_d5_ext.json"), encoding="utf-8"))
    assert shipped["schema"] == "ecdlp.t2139.rows/1" and sexc["schema"] == "ecdlp.t2139.exceptions/1"
    assert shipped["A_min"] == 3 and shipped["A_max"] == A_MAX and shipped["p_list"] == E.P_SMALL
    assert shipped["cols"] == ["A", "p", "g", "c2", "c3", "universal_count", "extra_count", "over_count", "is_exception"]
    rows = shipped["rows"]; entries = sexc["entries"]
    expected = set((A, p) for p in E.P_SMALL for A in range(3, A_MAX + 1) if A % p != 0 and E.ord_mod(p, A) == 5)
    assert len(expected) == len(rows) == 290
    qmod = {int(k): v for k, v in shipped["quintic_moduli"].items()}
    assert sorted(qmod) == sorted(set(p for A, p in expected)) and len(qmod) == 32
    for p, h in qmod.items():
        assert len(h) == 6 and h[-1] == 1 and E.is_irreducible(h, p), ("quintic", p)
    ent_by = {(e["A"], e["p"]): e for e in entries}
    assert len(ent_by) == len(entries) == 64

    seen = set()
    total_c3 = total_univ = total_extra = total_over = 0
    univ_cells = 0; exc_cells = 0; frob_ok = 0; c2_ok = 0
    gcd_hist = Counter(); os_hist = Counter(); ap_hist = Counter()
    positive_total = 0; total_orbits = 0; max_gd_global = 0
    over_list = []; cell638 = None
    for row in rows:
        assert len(row) == 9
        A, p, g, c2s, c3s, univ_s, extra_s, over_s, is_exc = row
        assert (A, p) in expected and (A, p) not in seen
        seen.add((A, p))
        h = qmod[p]; g = [int(x) for x in g]
        assert E.exact_order(g, A, h, p), ("root", A, p)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, h, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, h, p)) == mu_t[i + 1], ("closure", A, p)
        assert tuple(E.pmulmod(mu[A - 1], g, h, p)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], h, p)) == one_t, ("inv", A, p)
        minus_one = tuple([p - 1])
        assert (minus_one in set(mu_t)) == (A % 2 == 0)
        c2 = 1 if A % 2 == 0 else 0
        if c2:
            assert E.pmulmod(mu[A // 2], mu[A // 2], h, p) == [1] and E.fadd([1], mu[A // 2], p) == [0]
        assert c2s == c2; c2_ok += 1
        c3 = sorted(E.close3_fast(mu, h, p)); assert len(c3) == c3s
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
        univ_list = sorted(universal)
        if universal:
            univ_cells += 1; assert universal.issubset(set(c3))
        assert univ_s == len(univ_list)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(extra) == extra_s and len(c3) == len(extra) + len(univ_list)
        total_c3 += len(c3); total_univ += len(univ_list); total_extra += len(extra)
        assert bool(is_exc) == bool(extra)
        if extra:
            exc_cells += 1
            key = (A, p); assert key in ent_by
            e = ent_by[key]
            assert e["c2"] == c2 and e["c3"] == len(c3) and e["extra_count"] == len(extra)
            assert e["universal_pairs"] == [list(x) for x in univ_list]
            p2 = p * p
            g2 = e["g2"]; gpad = list(g) + [0] * (5 - len(g))
            assert len(g2) == 5 and all(0 <= x < p2 and (x - gpad[i]) % p == 0 for i, x in enumerate(g2)), ("g2 lift", key)
            assert rpow(g2, A, h, p2) == [1], ("g2 order", key)
            g2calc = hensel_g2(g, A, h, p)
            assert [x % p2 for x in g2calc] == g2
            gp2 = [[1]]
            for _ in range(1, A): gp2.append(rmul(gp2[-1], g2, h, p2))
            units = [k for k in range(1, A) if math.gcd(k, A) == 1]
            # U_A orbits
            orbits = {}
            for (a, b) in extra:
                o = orbit_key(a, b, A, units)
                orbits.setdefault(o, []).append((a, b))
            pairs = e["pairs"]; assert len(pairs) == len(extra)
            pmap = {(a, b): (gd, ov) for a, b, gd, ov in pairs}
            assert set(pmap) == set(extra)
            gcds = []; over_in_cell = []
            for (a, b) in extra:
                o = orbit_key(a, b, A, units)
                stab = len(units) // len(o)
                gd = stab * len(orbits[o])
                if key == (638, 59):
                    assert E.gcd_degree(A, p, a, b) == gd, ("gd poly", a, b, gd)
                val = radd(rmul(gp2[b], radd(gp2[a], [1], p2), h, p2), [1], p2)
                ov = 1 if val == [0] else 0
                assert pmap[(a, b)] == (gd, ov), ("pair record", key, a, b)
                gcds.append(gd); gcd_hist[gd] += 1
                if ov:
                    over_in_cell.append([a, b]); over_list.append([A, p, a, b, gd])
            total_over += len(over_in_cell)
            assert e["over_count"] == len(over_in_cell) and e["over_pairs"] == over_in_cell
            assert e["max_gcd_degree"] == max(gcds); max_gd_global = max(max_gd_global, max(gcds))
            pat = sorted((len(o), len(lst), sum(1 for x in lst if x in set(tuple(y) for y in over_in_cell))) for o, lst in orbits.items())
            ship_pat = sorted((o["size"], o["actual"], o["over"]) for o in e["orbit_pattern"])
            assert pat == ship_pat, ("orbit pattern", key)
            assert e["n_orbits"] == len(pat)
            pos = sum(x[0] for x in pat)
            assert e["positive_pairs_total"] == pos and e["reconciliation_ok"] is True
            assert sum(x[1] for x in pat) == len(extra) and pos >= len(extra)
            positive_total += pos; total_orbits += len(pat)
            for (s, ac, ovc) in pat:
                os_hist[s] += 1; ap_hist[ac] += 1
            eset = set(extra)
            assert set(((p * a) % A, (p * b) % A) for a, b in eset) == eset, ("frob", key)
            frob_ok += 1
            if key == (638, 59):
                g3calc = hensel_g3(g2, A, h, p); p3 = p ** 3
                gp3 = [[1]]
                for _ in range(1, A): gp3.append(rmul(gp3[-1], g3calc, h, p3))
                oh = e.get("over_hensel", [])
                assert len(oh) == 12 and len(over_in_cell) == 12
                for rec in oh:
                    a, b = rec["a"], rec["b"]; assert (a, b) in set(tuple(x) for x in over_in_cell)
                    gd = E.gcd_degree(A, p, a, b); assert gd == 10 and rec["deg_gcd"] == 10
                    assert (p * a) % A == a and (p * b) % A == b and rec["frobenius_fixed"] is True
                    stab_units = [u for u in units if (u * a) % A == a and (u * b) % A == b]
                    assert len(stab_units) == 10 == rec["stabilizer_size"]
                    r2z = r3z = 0
                    for u in stab_units:
                        aa = (u * a) % A; bb = (u * b) % A
                        v2 = radd(rmul(gp2[bb], radd(gp2[aa], [1], p2), h, p2), [1], p2)
                        v3 = radd(rmul(gp3[bb], radd(gp3[aa], [1], p3), h, p3), [1], p3)
                        if v2 == [0]: r2z += 1
                        if v3 == [0]: r3z += 1
                    assert r2z == 10 and r3z == 0
                    assert rec["common_roots_mod_p2_zero"] == 10 and rec["common_roots_mod_p3_zero"] == 0
                    vp = 2 * r2z; assert vp == 2 * gd == 20 and rec["vp_derived"] == 20
                    assert [int(x) for x in rec["g2"]] == g2 and [int(x) for x in rec["g3"]] == g3calc
                cell638 = {"A": A, "p": p, "c3": len(c3), "extra": len(extra), "over": len(over_in_cell),
                           "gcd_hist": {str(k): Counter(gcds)[k] for k in sorted(set(gcds))},
                           "max_gcd_degree": max(gcds), "n_orbits": len(pat), "positive_pairs_total": pos,
                           "orbit_size_hist": {str(k): Counter(x[0] for x in pat)[k] for k in sorted(set(x[0] for x in pat))},
                           "actual_per_orbit_hist": {str(k): Counter(x[1] for x in pat)[k] for k in sorted(set(x[1] for x in pat))},
                           "over_orbit_size_hist": {str(k): Counter(x[0] for x in pat if x[2] > 0)[k] for k in sorted(set(x[0] for x in pat if x[2] > 0))},
                           "over_orbit_actual_hist": {str(k): Counter(x[1] for x in pat if x[2] > 0)[k] for k in sorted(set(x[1] for x in pat if x[2] > 0))},
                           "over_orbit_count": sum(1 for x in pat if x[2] > 0),
                           "over_pairs_frobenius_fixed": sum(1 for d in oh if d["frobenius_fixed"]),
                           "over_gcd_values": [10], "over_vp_values": [20],
                           "over_common_roots_mod_p2_zero": [10], "over_common_roots_mod_p3_zero": [0]}
            else:
                assert not over_in_cell and e["over_count"] == 0 and "over_hensel" not in e
    assert seen == expected
    assert exc_cells == 64 and len(ent_by) == 64 and frob_ok == 64
    assert total_c3 == 1888 and total_univ == 160 and total_extra == 1728 and univ_cells == 80
    assert total_over == 12 and len(over_list) == 12
    assert all(x[0] == 638 and x[1] == 59 and x[4] == 10 for x in over_list)
    assert cell638 is not None
    over_list.sort()
    result = {
        "ok": True, "A_min": 3, "A_max": A_MAX, "p_range": [5, 200],
        "cells_scanned": len(rows), "quintic_fields": len(qmod),
        "c2_matches_char0": c2_ok,
        "c3_total": total_c3, "universal_pairs_present": total_univ, "universal_cells": univ_cells,
        "actual_extra_pairs": total_extra, "exception_cells": exc_cells,
        "overlift_cells": [[638, 59]], "overlift_cell_count": 1,
        "overlift_actual_pairs": total_over, "overlift_list": over_list,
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
    print("T-2139 verifier OK: 290 cells, 32 quintic fields, 64 exception cells, 1728 extra pairs, 1 overlift cell (638,59) with 12 pairs (vp=20=2*gcd), 60354 positive pairs; %.2fs"
          % (time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
