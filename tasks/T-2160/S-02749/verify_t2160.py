#!/usr/bin/env python3
"""T-2160 stdlib verifier: p=11, A=60m over-lift family (m=1..10).

Reads shipped rows_t2160.json and results_t2160.json and recomputes from scratch:
  * all 10 cells A=60m, p=11; d=ord_A(11), phi(A), Rabin-test of F_{11^d} moduli,
    explicit primitive A-th roots, |mu_A|=A, powers/inverses/closure and -1 in mu_A
    iff 2|A;
  * close2/close3 pairs, the 2 universal pairs per cell, local lift flags and Hensel
    lift g2 mod 11^2 (g2=g mod 11, g2^A=1 mod 121);
  * exact integer resultants, v_11 and gcd degrees for all 720 extra pairs directly,
    U_A orbit catalogs, positive-gcd unions and Frobenius closure 10/10;
  * over-lift laws dg=d*floor(2m/d), v_11=2*dg and R=11^v for 6 pairs per cell
    (60 total), and flag 0 with v_11=deg gcd for the other 660 extra pairs;
  * verdict flags and shipped results JSON equality.

Stdlib only, deterministic, no peer code executed.  Last stdout line:
ECDLP_RESULT_JSON: {...} (<6 KB) matching reproduce.expected.
"""
import json, math, os, sys, time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

P = 11
MS = list(range(1, 11))
AS = [60 * m for m in MS]
EXPECT_D = [2, 2, 6, 4, 10, 6, 6, 8, 18, 10]
EXPECT_PHI = [16, 32, 48, 64, 80, 96, 96, 128, 144, 160]
EXPECT_C3 = [29, 119, 29, 119, 29, 119, 29, 119, 29, 119]
EXPECT_EXTRA = [27, 117, 27, 117, 27, 117, 27, 117, 27, 117]
EXPECT_OVER_DG = [2, 4, 6, 8, 10, 12, 12, 16, 18, 20]
EXPECT_OVER_V = [4, 8, 12, 16, 20, 24, 24, 32, 36, 40]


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


PHIS = build_phis(600)
for A in AS:
    E.PHI[A] = PHIS[A]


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


def orbit_key(a, b, A, units):
    return frozenset(((k * a) % A, (k * b) % A) for k in units)


def main():
    t0 = time.time()
    shipped = json.load(open(os.path.join(HERE, "rows_t2160.json"), encoding="utf-8"))
    shipped_res = json.load(open(os.path.join(HERE, "results_t2160.json"), encoding="utf-8"))
    assert shipped["schema"] == "ecdlp.t2160.rows/1" and shipped["p"] == P
    assert shipped["m_list"] == MS and shipped["A_list"] == AS
    entries = shipped["entries"]
    assert len(entries) == 10
    ent_by = {(e["m"], e["A"]): e for e in entries}
    assert sorted(ent_by) == [(m, A) for m, A in zip(MS, AS)]
    total_extra = total_univ = total_c3 = total_over = total_unflagged = total_over_orbits = 0
    total_positive = 0; frob_ok = 0
    hist_odd = Counter(); hist_even = Counter()
    for m, A in zip(MS, AS):
        e = ent_by[(m, A)]
        d = E.ord_mod(P, A)
        phi = len(PHIS[A]) - 1
        assert d == EXPECT_D[m - 1] and phi == EXPECT_PHI[m - 1]
        h = e["modulus"]
        assert len(h) == d + 1 and h[-1] == 1 and E.is_irreducible(h, P), ("Rabin mod", m)
        assert e["d"] == d and e["phi"] == phi
        g = [int(x) for x in e["g"]]
        assert E.exact_order(g, A, h, P), ("root order", m)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, h, P)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A and mu[0] == [1]
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, h, P)) == mu_t[i + 1], ("closure", m)
        assert tuple(E.pmulmod(mu[A - 1], g, h, P)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], h, P)) == one_t, ("inverse", m)
        assert ((P - 1,) in set(mu_t)) == (A % 2 == 0)
        c2 = 1 if A % 2 == 0 else 0
        if c2:
            assert mu[A // 2] == [P - 1] and E.fadd([1], mu[A // 2], P) == [0]
        assert e["c2"] == c2
        c3 = sorted(E.close3_fast(mu, h, P))
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
        assert len(universal) == 2 and universal.issubset(set(c3))
        univ_list = sorted(universal)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(c3) == EXPECT_C3[m - 1] and len(extra) == EXPECT_EXTRA[m - 1]
        assert e["c3"] == len(c3) and e["universal_pairs"] == [list(x) for x in univ_list]
        assert e["extra_count"] == len(extra)
        total_c3 += len(c3); total_univ += len(univ_list); total_extra += len(extra)
        # Hensel lift g2 mod 11^2
        g2calc = hensel_g2(g, A, h, P)
        g2 = [int(x) for x in e["g2"]]
        assert g2 == g2calc and len(g2) == d and all(0 <= x < P * P for x in g2)
        assert rpow(g2, A, h, P * P) == [1]
        assert all((g2[i] - g[i]) % P == 0 for i in range(d))
        p2 = P * P
        gp2 = [[1]]
        for _ in range(1, A): gp2.append(rmul(gp2[-1], g2, h, p2))
        # direct exact resultants, v_11, gcd degrees, local flags for every extra pair
        res_tab = E.resultants_table(A, extra)
        fresh_pairs = []; flag_map = {}; gd_map = {}; v_map = {}; r_map = {}
        flagged = []
        for (a, b) in extra:
            r = res_tab[(a, b)]
            assert r != 0
            v = E.vp(r, P); gd = E.gcd_degree(A, P, a, b)
            val = radd(rmul(gp2[b], radd(gp2[a], [1], p2), h, p2), [1], p2)
            flag = 1 if val == [0] else 0
            flag_map[(a, b)] = flag; gd_map[(a, b)] = gd; v_map[(a, b)] = v; r_map[(a, b)] = r
            fresh_pairs.append([a, b, str(r), v, gd, flag])
            if flag:
                flagged.append((a, b))
        assert e["pairs"] == fresh_pairs, ("pair records mismatch", m)
        pred_dg = d * (2 * m // d)
        assert pred_dg == EXPECT_OVER_DG[m - 1] and 2 * pred_dg == EXPECT_OVER_V[m - 1]
        assert e["pred_over_gcd"] == pred_dg and e["pred_over_v"] == 2 * pred_dg
        assert len(flagged) == 6 and e["overlift_count"] == 6 and e["overlift_pairs"] == [list(x) for x in flagged]
        for (a, b) in flagged:
            gd = gd_map[(a, b)]; v = v_map[(a, b)]; r = r_map[(a, b)]
            assert gd == pred_dg and v == 2 * gd == EXPECT_OVER_V[m - 1] and r == P ** v
        unflagged = [pr for pr in extra if not flag_map[pr]]
        assert len(unflagged) == len(extra) - 6 and e["unflagged_count"] == len(unflagged)
        for (a, b) in unflagged:
            assert flag_map[(a, b)] == 0 and v_map[(a, b)] == gd_map[(a, b)]
        total_over += len(flagged); total_unflagged += len(unflagged)
        # U_A orbits / reconciliation / positive-gcd unions
        units = [k for k in range(1, A) if math.gcd(k, A) == 1]
        assert len(units) == phi
        orbits = defaultdict(list)
        for pr in extra:
            orbits[orbit_key(pr[0], pr[1], A, units)].append(pr)
        orbit_size_hist = Counter(); overlay_orbit_count = 0; pos_total = 0
        orbit_catalog = []
        for o, lst in sorted(orbits.items(), key=lambda kv: (len(kv[0]), sorted(kv[1]))):
            size = len(o); actual = len(lst); pos_total += size
            stab = phi // size
            assert phi % size == 0
            flags_in = sum(1 for pr in lst if flag_map[pr])
            gcd_formula = stab * actual
            assert all(gd_map[pr] == gcd_formula for pr in lst), ("orbit-gcd", m, size, actual)
            if flags_in:
                overlay_orbit_count += 1
                assert flags_in == 2
            orbit_size_hist[size] += 1
            orbit_catalog.append({"size": size, "actual": actual, "gcd_degree": gcd_formula,
                                  "overlift_pairs": flags_in,
                                  "pairs": [[pr[0], pr[1], flag_map[pr]] for pr in sorted(lst)]})
        assert overlay_orbit_count == 3 and e["overlift_orbit_count"] == 3
        assert e["orbits"] == orbit_catalog, ("orbit catalog mismatch", m)
        assert e["orbit_count"] == len(orbit_catalog)
        assert e["orbit_size_hist"] == {str(k): orbit_size_hist[k] for k in sorted(orbit_size_hist)}
        assert e["positive_pairs_total"] == pos_total
        assert sum(o["actual"] for o in orbit_catalog) == len(extra)
        total_over_orbits += overlay_orbit_count; total_positive += pos_total
        if m % 2 == 1:
            assert dict(orbit_size_hist) == {4: 9, 16: 9} and pos_total == 180
            hist_odd.update(orbit_size_hist)
        else:
            assert dict(orbit_size_hist) == {4: 9, 16: 12, 32: 39} and pos_total == 1476
            hist_even.update(orbit_size_hist)
        eset = set(extra)
        assert set(((P * a) % A, (P * b) % A) for a, b in eset) == eset, ("frob", m)
        assert e["frobenius_extra_closed"] is True
        frob_ok += 1
        if A == 240:
            assert d == 4 and len(flagged) == 6 and all(gd_map[pr] == 8 and v_map[pr] == 16 and r_map[pr] == P ** 16 for pr in flagged)
    assert total_c3 == 740 and total_univ == 20 and total_extra == 720
    assert total_over == 60 and total_unflagged == 660 and total_over_orbits == 30
    assert total_positive == 8280 and frob_ok == 10
    assert dict(hist_odd) == {4: 45, 16: 45} and dict(hist_even) == {4: 45, 16: 60, 32: 195}
    result = {
        "ok": True, "p": P, "m_range": [1, 10], "A_list": AS,
        "d_list": EXPECT_D, "phi_list": EXPECT_PHI,
        "c3_list": EXPECT_C3, "universal_pairs_per_cell": 2, "universal_total": total_univ,
        "extra_list": EXPECT_EXTRA, "extra_total": total_extra,
        "overlift_pairs_per_cell": 6, "overlift_total": total_over,
        "unflagged_extra_total": total_unflagged,
        "overlift_orbits_per_cell": 3, "overlift_orbits_total": total_over_orbits,
        "overlift_deg_gcd_list": EXPECT_OVER_DG, "overlift_v11_list": EXPECT_OVER_V,
        "overlift_R_equals_11_pow": True,
        "cell_240_11": {"d": 4, "overlift_pairs": 6, "deg_gcd": 8, "v11": 16, "R": "11^16"},
        "orbit_size_hist_odd": {str(k): hist_odd[k] // 5 for k in sorted(hist_odd)},
        "orbit_size_hist_even": {str(k): hist_even[k] // 5 for k in sorted(hist_even)},
        "positive_pairs_total_odd_cell": 180, "positive_pairs_total_even_cell": 1476,
        "positive_pairs_total": total_positive,
        "frobenius_extra_closed_cells": frob_ok,
        "named_discrepancies": ["task/H/criterion text says 'all other 714 extra pairs' but 720 extra - 60 over-lift = 660 unflagged pairs; all 660 have local lift flag 0 and exact v_11=deg gcd"],
        "H_verdict": "supports",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    assert shipped_res == result, ("results mismatch", [k for k in result if shipped_res.get(k) != result[k]])
    print("T-2160 verifier OK: 10 cells A=60m p=11, c3 740=20 univ+720 extra (60 overlift/3 orbits each, 660 unflagged), dg/v lists %s/%s, exact R=11^v on overlift 60/60, unflagged v=gd 660/660, orbits odd {4:9,16:9} even {4:9,16:12,32:39}, positive 8280, frob 10/10; %.2fs"
          % (EXPECT_OVER_DG, EXPECT_OVER_V, time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
