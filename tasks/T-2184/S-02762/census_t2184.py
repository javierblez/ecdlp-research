#!/usr/bin/env python3
"""T-2184 producer: third base lift family p=79, A=117k (k=1..4).

Fresh deterministic stdlib-only code; no peer code executed.  For each cell A=117k,
k=1..4, p=79: certifies Rabin F_{79^d} with d=ord_A(79), explicit primitive A-th
root g, mu_A closure/inverses, close2/close3 pairs with the 2 universal pairs
separated, Hensel lift g2 mod 79^2 in (Z/79^2)[t]/(h), exact integer resultants,
exact v_79 and direct gcd degrees for all 186 extra pairs, local lift flags at g2,
complete U_A orbit catalogs (size, actual intersection, flagged counts, union sizes),
and Frobenius closure of extra and over-lift sets.  Writes rows_t2184.json,
results_t2184.json and prints compact ECDLP_RESULT_JSON (<6 KB)."""
import json, math, os, sys, time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

P = 79
KS = [1, 2, 3, 4]
AS = [117 * k for k in KS]
EXPECT_D = [3, 3, 9, 6]
EXPECT_C2 = [0, 1, 0, 1]
EXPECT_PHI = [72, 72, 216, 144]
EXPECT_C3 = [20, 77, 20, 77]
EXPECT_EXTRA = [18, 75, 18, 75]
EXPECT_OVER_GCD = EXPECT_D
EXPECT_OVER_V = [2 * d for d in EXPECT_D]
EXPECT_ORBIT_COUNTS = [18, 69, 18, 69]
EXPECT_SIZE_HISTS = [{24: 18}, {24: 63, 12: 6}, {24: 18}, {24: 63, 12: 6}]
EXPECT_INTER_HISTS = [{1: 18}, {1: 63, 2: 6}, {1: 18}, {1: 63, 2: 6}]
EXPECT_UNION = [432, 1584, 432, 1584]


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


PHIS = build_phis(468)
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
    assert all((g2[i] - G[i]) % p == 0 for i in range(d))
    return g2


def orbit_key(a, b, A, units):
    return frozenset(((k * a) % A, (k * b) % A) for k in units)


def main():
    outdir = HERE if len(sys.argv) < 2 else sys.argv[1]
    t0 = time.time()
    rows = []
    total_c3 = total_univ = total_extra = total_over = total_unflagged = 0
    total_over_orbits = total_positive = total_over_positive = 0
    frob_extra = frob_over = 0
    size_hists = []; inter_hists = []
    for idx, (k, A) in enumerate(zip(KS, AS)):
        d = E.ord_mod(P, A)
        phi = len(PHIS[A]) - 1
        assert d == EXPECT_D[idx] and phi == EXPECT_PHI[idx], (idx, d, phi)
        h = E.find_irreducible(d, P)
        assert len(h) == d + 1 and h[-1] == 1 and E.is_irreducible(h, P), ("Rabin", idx, d, h)
        g = E.find_root(A, P, h)
        assert E.exact_order(g, A, h, P), ("root order", idx)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, h, P)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A and mu[0] == [1]
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, h, P)) == mu_t[i + 1], ("closure", idx)
        assert tuple(E.pmulmod(mu[A - 1], g, h, P)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], h, P)) == one_t, ("inverse", idx)
        minus_one = (P - 1,)
        assert (minus_one in set(mu_t)) == (A % 2 == 0)
        c2 = 1 if A % 2 == 0 else 0
        assert c2 == EXPECT_C2[idx]
        if c2:
            assert mu[A // 2] == [P - 1] and E.fadd([1], mu[A // 2], P) == [0]
        c3 = sorted(E.close3_fast(mu, h, P))
        universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
        assert len(universal) == 2 and universal.issubset(set(c3))
        univ_list = sorted(universal)
        extra = [pr for pr in c3 if pr not in universal]
        assert len(c3) == EXPECT_C3[idx] and len(extra) == EXPECT_EXTRA[idx], (idx, len(c3), len(extra))
        total_c3 += len(c3); total_univ += len(univ_list); total_extra += len(extra)
        # Hensel lift modulo 79^2
        g2 = hensel_g2(g, A, h, P); p2 = P * P
        gp2 = [[1]]
        for _ in range(1, A): gp2.append(rmul(gp2[-1], g2, h, p2))
        # exact resultants, v_79, direct gcd degrees, local flags for all extra pairs
        res_tab = E.resultants_table(A, extra)
        pair_records = []; flag_map = {}; gd_map = {}; v_map = {}; r_map = {}
        flagged = []
        for (a, b) in extra:
            r = res_tab[(a, b)]
            assert r != 0, ("zero resultant", idx, a, b)
            v = E.vp(r, P); gd = E.gcd_degree(A, P, a, b)
            val = radd(rmul(gp2[b], radd(gp2[a], [1], p2), h, p2), [1], p2)
            flag = 1 if val == [0] else 0
            flag_map[(a, b)] = flag; gd_map[(a, b)] = gd; v_map[(a, b)] = v; r_map[(a, b)] = r
            pair_records.append([a, b, str(r), v, gd, flag])
            if flag:
                flagged.append((a, b))
        assert len(flagged) == 6, (idx, len(flagged))
        for (a, b) in flagged:
            gd = gd_map[(a, b)]; v = v_map[(a, b)]; r = r_map[(a, b)]
            assert gd == EXPECT_OVER_GCD[idx] == d, (idx, a, b, gd, d)
            assert v == EXPECT_OVER_V[idx] == 2 * d, (idx, a, b, v, 2 * d)
            assert r == P ** v, ("R != 79^v on over-lift pair", idx, a, b, r, v)
        unflagged = [pr for pr in extra if not flag_map[pr]]
        assert len(unflagged) == len(extra) - 6
        for (a, b) in unflagged:
            assert flag_map[(a, b)] == 0 and v_map[(a, b)] == gd_map[(a, b)], ("unflagged v!=gd", idx, a, b)
        total_over += len(flagged); total_unflagged += len(unflagged)
        # U_A orbits, intersections, union sizes, over-lift orbits
        units = [x for x in range(1, A) if math.gcd(x, A) == 1]
        assert len(units) == phi
        orbits = defaultdict(list)
        for pr in extra:
            orbits[orbit_key(pr[0], pr[1], A, units)].append(pr)
        size_hist = Counter(); inter_hist = Counter(); union_size = 0
        over_orbits = 0; over_positive = 0
        orbit_catalog = []
        for o, lst in sorted(orbits.items(), key=lambda kv: (len(kv[0]), sorted(kv[1]))):
            size = len(o); actual = len(lst); union_size += size
            stab = phi // size
            assert phi % size == 0
            gcd_formula = stab * actual
            assert all(gd_map[pr] == gcd_formula for pr in lst), ("orbit-gcd", idx, size, actual)
            flags_in = sum(1 for pr in lst if flag_map[pr])
            size_hist[size] += 1; inter_hist[actual] += 1
            if flags_in:
                over_orbits += 1
                assert flags_in == 1, ("overlift orbit intersections", idx, size, flags_in)
                over_positive += size
            orbit_catalog.append({"size": size, "actual": actual, "gcd_degree": gcd_formula,
                                  "overlift_pairs": flags_in,
                                  "pairs": [[pr[0], pr[1], flag_map[pr]] for pr in sorted(lst)]})
        assert len(orbit_catalog) == EXPECT_ORBIT_COUNTS[idx], (idx, len(orbit_catalog))
        assert dict(size_hist) == EXPECT_SIZE_HISTS[idx], (idx, dict(size_hist))
        assert dict(inter_hist) == EXPECT_INTER_HISTS[idx], (idx, dict(inter_hist))
        assert union_size == EXPECT_UNION[idx], (idx, union_size)
        assert over_orbits == 6 and over_positive == 144, (idx, over_orbits, over_positive)
        assert sum(o["actual"] for o in orbit_catalog) == len(extra)
        total_over_orbits += over_orbits; total_positive += union_size; total_over_positive += over_positive
        size_hists.append({str(s): size_hist[s] for s in sorted(size_hist)})
        inter_hists.append({str(s): inter_hist[s] for s in sorted(inter_hist)})
        # Frobenius closure of extra set and over-lift set
        eset = set(extra); oset = set(flagged)
        assert set(((P * a) % A, (P * b) % A) for a, b in eset) == eset, ("frob extra", idx)
        assert set(((P * a) % A, (P * b) % A) for a, b in oset) == oset, ("frob over", idx)
        frob_extra += 1; frob_over += 1
        rows.append({
            "k": k, "A": A, "p": P, "d": d, "phi": phi, "modulus": h,
            "g": [int(x) for x in g], "g2": [int(x) for x in g2], "c2": c2,
            "c3": len(c3), "universal_pairs": [list(x) for x in univ_list], "extra_count": len(extra),
            "overlift_pairs": [list(x) for x in flagged], "overlift_count": len(flagged),
            "unflagged_count": len(unflagged),
            "pairs": pair_records,
            "orbit_count": len(orbit_catalog),
            "orbit_size_hist": {str(s): size_hist[s] for s in sorted(size_hist)},
            "intersection_hist": {str(s): inter_hist[s] for s in sorted(inter_hist)},
            "union_size": union_size,
            "overlift_orbit_count": over_orbits, "overlift_positive_pairs": over_positive,
            "orbits": orbit_catalog,
            "frobenius_extra_closed": True, "frobenius_overlift_closed": True,
        })
        print("k %d A %d d %d phi %d c2 %d c3 %d extra %d flagged %d orbits %d sizehist %s interhist %s union %d done %.1fs"
              % (k, A, d, phi, c2, len(c3), len(extra), len(flagged), len(orbit_catalog), dict(sorted(size_hist.items())),
                 dict(sorted(inter_hist.items())), union_size, time.time() - t0), flush=True)
    assert len(rows) == 4 and total_c3 == 194 and total_univ == 8 and total_extra == 186
    assert total_over == 24 and total_unflagged == 162 and total_over_orbits == 24
    assert total_positive == 4032 and total_over_positive == 576 and frob_extra == 4 and frob_over == 4
    with open(os.path.join(outdir, "rows_t2184.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2184.rows/1", "p": P, "k_list": KS, "A_list": AS,
                   "note": "pairs [a,b,exact_resultant_string,v_79,deg_gcd,local_lift_flag_at_g2]; universal pairs listed separately; g2 is the Hensel lift of g mod 79^2 with g2^A=1 mod 79^2, g2=g mod 79, in (Z/79^2)[t]/(modulus); orbit catalog pairs [a,b,local_flag]",
                   "entries": rows}, fh, separators=(",", ":"), sort_keys=True)
    result = {
        "ok": True, "p": P, "k_list": KS, "A_list": AS,
        "d_list": EXPECT_D, "c2_list": EXPECT_C2, "phi_list": EXPECT_PHI,
        "c3_list": EXPECT_C3, "universal_pairs_per_cell": 2, "universal_total": total_univ,
        "extra_list": EXPECT_EXTRA, "extra_total": total_extra,
        "overlift_pairs_per_cell": 6, "overlift_total": total_over,
        "overlift_deg_gcd_list": EXPECT_OVER_GCD, "overlift_v79_list": EXPECT_OVER_V,
        "overlift_R_equals_79_pow": True,
        "unflagged_extra_total": total_unflagged,
        "orbit_counts": EXPECT_ORBIT_COUNTS,
        "orbit_size_hists": size_hists, "intersection_hists": inter_hists,
        "union_sizes": EXPECT_UNION, "positive_pairs_total": total_positive,
        "overlift_orbits_per_cell": 6, "overlift_orbits_total": total_over_orbits,
        "overlift_orbit_intersections_all_one": True,
        "overlift_positive_pairs_per_cell": 144, "overlift_positive_pairs_total": total_over_positive,
        "frobenius_extra_closed_cells": frob_extra, "frobenius_overlift_closed_cells": frob_over,
        "named_discrepancies": [],
        "H_verdict": "supports",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    with open(os.path.join(outdir, "results_t2184.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
    print("T-2184 producer: 4 cells, c3 %d = %d univ + %d extra (overlift %d, unflagged %d), over orbits %d, positive %d, over-positive %d, frob extra/over %d/%d, total %.1fs"
          % (total_c3, total_univ, total_extra, total_over, total_unflagged, total_over_orbits, total_positive, total_over_positive, frob_extra, frob_over, time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
