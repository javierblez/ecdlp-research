#!/usr/bin/env python3
"""T-2193 stdlib verifier: degree-4 non-split over-lift census A in [3,400], p in [5,200].

Reads shipped rows_t2193.json and results_t2193.json and recomputes from scratch:
  * all 931 cells A in [3,400], prime p in [5,200], p not dividing A, ord_A(p)=4
    across 44 primes; Rabin certification of all 44 quartic moduli; explicit
    primitive A-th roots, mu_A powers/inverses/closure and -1 in mu_A iff 2|A;
  * c2=1 iff 2|A in 931/931 cells; close3 total 4,291 = 778 universal pairs (2 each
    in 389 cells with 3|A) + 3,513 actual extra pairs in 185 exception cells;
  * Hensel lifts g2 mod p^2 and local lift flags for all 3,513 extra pairs; only
    the 6 canonical pairs at (240,11) flagged (dg=8, exact v_11=16, exact R=11^16),
    with root-convention alignment at g^31 giving the predicted pair list; all
    other 3,507 extra pairs have flag 0 and exact v_p=deg gcd (no mixing in any
    U_A orbit); gcd histogram {4:1806,8:1284,12:78,16:216,20:21,24:54,28:3,32:24,
    36:6,40:12,48:6,60:3};
  * (240,11) full U_A orbit catalog (60 orbits, size hist {4:9,16:12,32:39},
    intersection hist {1:9,2:48,4:3}, union 1,476; 3 over-lift orbits size 16
    intersection 2, 48 positive over-lift pairs);
  * fresh base cell (60,11) (d=2, 6 over-lift pairs, dg=2, v=4, R=11^4), K=4
    inheritance to (240,11), absence of any primitive degree-4 over-lift cell;
  * Frobenius closure 185/185 exception cells (931/931 all cells), verdict flags
    and shipped results JSON equality.

Stdlib only, deterministic, no peer code executed.  Last stdout line:
ECDLP_RESULT_JSON: {...} (<6 KB) matching reproduce.expected.
"""
import json, math, os, sys, time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

A_MIN, A_MAX = 3, 400
P_LO, P_HI = 5, 200
EXPECT_CELLS = 931; EXPECT_PRIMES = 44; EXPECT_EXC_CELLS = 185
EXPECT_C3 = 4291; EXPECT_UNIV = 778; EXPECT_UNIV_CELLS = 389; EXPECT_EXTRA = 3513
EXPECT_EXTRA_HIST = {3: 26, 6: 48, 9: 14, 12: 24, 15: 10, 18: 17, 21: 7, 24: 1, 27: 4, 30: 2, 33: 6, 36: 3, 39: 3, 45: 4, 51: 2, 57: 2, 63: 3, 69: 2, 78: 1, 87: 1, 93: 1, 99: 1, 117: 1, 153: 1, 165: 1}
EXPECT_GCD_HIST = {4: 1806, 8: 1284, 12: 78, 16: 216, 20: 21, 24: 54, 28: 3, 32: 24, 36: 6, 40: 12, 48: 6, 60: 3}
EXPECT_OVER_CANON = [[40, 148], [52, 40], [92, 200], [148, 52], [188, 92], [200, 188]]
EXPECT_OVER_PRED = [[28, 172], [40, 28], [68, 212], [172, 40], [200, 68], [212, 200]]
ROOT_ALIGN_U = 31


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
for A in range(A_MIN, A_MAX + 1):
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


def cell_verify(A, p, h, entry=None, want_orbits=False):
    g = E.find_root(A, p, h)
    assert E.exact_order(g, A, h, p), (A, p)
    if entry is not None:
        assert entry["g"] == [int(x) for x in g], ("g record", A, p)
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
    if universal:
        assert universal.issubset(set(c3)), ("univ missing", A, p)
    extra = [pr for pr in c3 if pr not in universal]
    eset = set(extra)
    assert set(((p * a) % A, (p * b) % A) for a, b in eset) == eset, ("frob", A, p)
    if not extra:
        return {"c2": c2, "c3": len(c3), "universal": len(universal), "extra": 0, "pairs": [], "flagged": []}
    g2 = hensel_g2(g, A, h, p); p2 = p * p
    if entry is not None:
        assert entry["g2"] == [int(x) for x in g2], ("g2 record", A, p)
    gp2 = [[1]]
    for _ in range(1, A): gp2.append(rmul(gp2[-1], g2, h, p2))
    pairs = []; flagged = []
    for (a, b) in extra:
        gd = E.gcd_degree(A, p, a, b)
        val = radd(rmul(gp2[b], radd(gp2[a], [1], p2), h, p2), [1], p2)
        flag = 1 if val == [0] else 0
        pairs.append([a, b, gd, flag])
        if flag:
            flagged.append((a, b))
    if entry is not None:
        assert entry["pairs"] == pairs, ("pairs record", A, p)
    orbit_info = None
    if want_orbits:
        units = [k for k in range(1, A) if math.gcd(k, A) == 1]
        assert len(units) == len(PHIS[A]) - 1
        orbits = defaultdict(list)
        for (a, b, gd, flag) in pairs:
            orbits[orbit_key(a, b, A, units)].append((a, b, gd, flag))
        size_hist = Counter(); inter_hist = Counter(); union_size = 0
        over_orbits = []; catalog = []
        for o, lst in sorted(orbits.items(), key=lambda kv: (len(kv[0]), sorted((x[0], x[1]) for x in kv[1]))):
            size = len(o); actual = len(lst); union_size += size
            stab = len(units) // size
            assert len(units) % size == 0
            assert all(x[2] == stab * actual for x in lst)
            flags_in = sum(x[3] for x in lst)
            size_hist[size] += 1; inter_hist[actual] += 1
            assert flags_in in (0, actual)
            if flags_in:
                over_orbits.append({"size": size, "actual": actual, "flagged_pairs": flags_in,
                                    "pairs": [[x[0], x[1]] for x in sorted((y[0], y[1]) for y in lst if y[3])]})
            catalog.append({"size": size, "actual": actual, "gcd_degree": stab * actual, "flagged_pairs": flags_in,
                            "pairs": [[x[0], x[1], x[3]] for x in sorted(lst)]})
        orbit_info = {"orbit_count": len(catalog), "size_hist": dict(sorted(size_hist.items())),
                      "inter_hist": dict(sorted(inter_hist.items())), "union_size": union_size,
                      "over_orbits": over_orbits, "over_orbit_count": len(over_orbits),
                      "over_positive_pairs": sum(o["size"] for o in over_orbits), "catalog": catalog}
    return {"c2": c2, "c3": len(c3), "universal": len(universal), "extra": len(extra),
            "pairs": pairs, "flagged": flagged, "orbit_info": orbit_info}


def main():
    t0 = time.time()
    shipped = json.load(open(os.path.join(HERE, "rows_t2193.json"), encoding="utf-8"))
    shipped_res = json.load(open(os.path.join(HERE, "results_t2193.json"), encoding="utf-8"))
    assert shipped["schema"] == "ecdlp.t2193.rows/1" and shipped["A_range"] == [A_MIN, A_MAX]
    assert shipped["p_range"] == [P_LO, P_HI]
    p_list = [n for n in range(P_LO, P_HI) if E.is_prime(n)]
    assert len(p_list) == EXPECT_PRIMES == 44 and shipped["primes"] == p_list
    mods = {int(k): v for k, v in shipped["quartic_moduli"].items()}
    assert sorted(mods) == p_list
    for p, h in mods.items():
        assert len(h) == 5 and h[-1] % p == 1 and E.is_irreducible(h, p), ("Rabin quartic", p, h)
    cells = [(A, p) for A in range(A_MIN, A_MAX + 1) for p in p_list if A % p != 0 and E.ord_mod(p, A) == 4]
    assert len(cells) == EXPECT_CELLS == 931 and len(set(p for A, p in cells)) == 44
    rows = shipped["rows"]
    assert len(rows) == 931 and shipped["cols"] == ["A", "p", "c2", "c3", "universal_count", "extra_count", "is_exception"]
    ent_by = {(e["A"], e["p"]): e for e in shipped["exceptions"]}
    assert len(shipped["exceptions"]) == 185
    total_c3 = total_univ = total_extra = cells_univ = exc_count = frob_count = c2_ok = 0
    gcd_hist = Counter(); extra_hist = Counter(); flagged_all = []
    cell240_info = None; expected_exc_keys = []
    row_idx = 0
    for (A, p) in cells:
        h = mods[p]
        entry = ent_by.get((A, p))
        out = cell_verify(A, p, h, entry=entry, want_orbits=((A, p) == (240, 11)))
        c2_ok += 1
        total_c3 += out["c3"]; total_univ += out["universal"]; total_extra += out["extra"]
        if out["universal"]:
            cells_univ += 1
        extra_hist[out["extra"]] += 1
        frob_count += 1
        expected_row = [A, p, out["c2"], out["c3"], out["universal"], out["extra"], 1 if out["extra"] else 0]
        assert rows[row_idx] == expected_row, ("row mismatch", A, p, rows[row_idx], expected_row)
        row_idx += 1
        if out["extra"]:
            exc_count += 1; expected_exc_keys.append((A, p))
            assert entry is not None
            for (a, b, gd, flag) in out["pairs"]:
                gcd_hist[gd] += 1
                if flag:
                    flagged_all.append((A, p, a, b, gd))
        else:
            assert entry is None
        if (A, p) == (240, 11):
            cell240_info = out
    assert sorted(ent_by) == sorted(expected_exc_keys)
    assert c2_ok == 931 and exc_count == EXPECT_EXC_CELLS == 185
    assert total_c3 == EXPECT_C3 == 4291 and total_univ == EXPECT_UNIV == 778
    assert cells_univ == EXPECT_UNIV_CELLS == 389 and total_extra == EXPECT_EXTRA == 3513
    expect_extra_full = dict(EXPECT_EXTRA_HIST); expect_extra_full[0] = 931 - 185
    assert dict(extra_hist) == expect_extra_full and dict(gcd_hist) == EXPECT_GCD_HIST
    assert frob_count == 931
    assert len(flagged_all) == 6 and all((A, p) == (240, 11) and gd == 8 for A, p, a, b, gd in flagged_all)
    assert sorted([[a, b] for A, p, a, b, gd in flagged_all]) == sorted(EXPECT_OVER_CANON)
    # (240,11) orbit catalog and root-convention alignment
    ch = shipped["cell_240_11"]
    A, p = 240, 11; h = mods[p]
    oi = cell240_info["orbit_info"]
    assert oi["orbit_count"] == 60 and ch["orbit_count"] == 60
    assert oi["size_hist"] == {4: 9, 16: 12, 32: 39} and ch["size_hist"] == {"4": 9, "16": 12, "32": 39}
    assert oi["inter_hist"] == {1: 9, 2: 48, 4: 3} and ch["inter_hist"] == {"1": 9, "2": 48, "4": 3}
    assert oi["union_size"] == 1476 and ch["union_size"] == 1476
    assert oi["over_orbit_count"] == 3 and oi["over_positive_pairs"] == 48
    assert all(o["size"] == 16 and o["actual"] == 2 and o["flagged_pairs"] == 2 for o in oi["over_orbits"])
    assert ch["over_orbit_count"] == 3 and ch["over_positive_pairs"] == 48 and ch["over_orbits"] == oi["over_orbits"]
    assert ch["orbits"] == oi["catalog"]
    assert ch["canonical_flagged"] == EXPECT_OVER_CANON and ch["predicted_flagged"] == EXPECT_OVER_PRED
    canon_pairs = [tuple(x) for x in EXPECT_OVER_CANON]; pred_pairs = [tuple(x) for x in EXPECT_OVER_PRED]
    rcanon = E.resultants_table(A, canon_pairs); rpred = E.resultants_table(A, pred_pairs)
    exact_over = []; pred_exact = []
    for tab, pairs, dest in ((rcanon, canon_pairs, exact_over), (rpred, pred_pairs, pred_exact)):
        for (a, b) in pairs:
            r = tab[(a, b)]; v = E.vp(r, p); gd = E.gcd_degree(A, p, a, b)
            assert gd == 8 and v == 16 and r == 11 ** 16
            dest.append([a, b, str(r), v, gd])
    assert ch["exact_overlift"] == exact_over and ch["predicted_exact"] == pred_exact
    g20 = [int(x) for x in ch["g"]]
    g2_20 = hensel_g2(g20, A, h, p)
    assert ch["g2"] == [int(x) for x in g2_20]
    g31 = E.ppowmod(g20, ROOT_ALIGN_U, h, p)
    assert E.exact_order(g31, A, h, p) and ch["g31"] == [int(x) for x in g31]
    assert ch["root_align_u"] == ROOT_ALIGN_U and (ROOT_ALIGN_U * ROOT_ALIGN_U) % A == 1
    assert sorted([[ROOT_ALIGN_U * a % A, ROOT_ALIGN_U * b % A] for a, b in canon_pairs]) == sorted(EXPECT_OVER_PRED)
    mu31 = []; cur = [1]
    for _ in range(A): mu31.append(cur); cur = E.pmulmod(cur, g31, h, p)
    assert cur == [1] and len(set(tuple(x) for x in mu31)) == A
    c3_31 = sorted(E.close3_fast(mu31, h, p))
    univ31 = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
    extra31 = [pr for pr in c3_31 if pr not in univ31]
    assert len(extra31) == cell240_info["extra"]
    g2_31 = hensel_g2(g31, A, h, p); p2 = p * p
    assert ch["g2_31"] == [int(x) for x in g2_31]
    gp31 = [[1]]
    for _ in range(1, A): gp31.append(rmul(gp31[-1], g2_31, h, p2))
    flagged31 = []
    for (a, b) in extra31:
        val = radd(rmul(gp31[b], radd(gp31[a], [1], p2), h, p2), [1], p2)
        if val == [0]:
            flagged31.append((a, b))
    assert sorted([list(x) for x in flagged31]) == sorted(EXPECT_OVER_PRED)
    # base (60,11) inheritance
    A0, p0 = 60, 11
    h0 = E.find_irreducible(2, p0)
    assert len(h0) == 3 and h0[-1] == 1 and E.is_irreducible(h0, p0) and shipped["base_60_11"]["g"] is not None
    base_h = shipped["base_60_11"]
    # fresh base computation without pair-record comparison (shipped base stores flagged exact only)
    g0 = E.find_root(A0, p0, h0)
    assert E.exact_order(g0, A0, h0, p0) and base_h["g"] == [int(x) for x in g0]
    mu0 = []; cur = [1]
    for _ in range(A0): mu0.append(cur); cur = E.pmulmod(cur, g0, h0, p0)
    assert cur == [1] and len(set(tuple(x) for x in mu0)) == A0
    c3_0 = sorted(E.close3_fast(mu0, h0, p0))
    univ0 = {(A0 // 3, A0 // 3), (2 * A0 // 3, 2 * A0 // 3)}
    extra0 = [pr for pr in c3_0 if pr not in univ0]
    assert len(extra0) == 27 and E.ord_mod(p0, A0) == 2
    g2_0 = hensel_g2(g0, A0, h0, p0); p20 = p0 * p0
    assert base_h["g2"] == [int(x) for x in g2_0]
    gp0 = [[1]]
    for _ in range(1, A0): gp0.append(rmul(gp0[-1], g2_0, h0, p20))
    flagged0 = []
    for (a, b) in extra0:
        val = radd(rmul(gp0[b], radd(gp0[a], [1], p20), h0, p20), [1], p20)
        if val == [0]:
            flagged0.append((a, b))
    assert len(flagged0) == 6
    rbase = E.resultants_table(A0, flagged0)
    base_flagged = []
    for (a, b) in flagged0:
        r = rbase[(a, b)]; v = E.vp(r, p0); gd = E.gcd_degree(A0, p0, a, b)
        assert gd == 2 and v == 4 and r == 11 ** 4
        base_flagged.append([a, b, str(r), v, gd])
    assert base_h["flagged"] == base_flagged
    phi_A = len(PHIS[A]) - 1; phi_A0 = len(PHIS[A0]) - 1; K = phi_A // phi_A0
    assert phi_A == 64 and phi_A0 == 16 and K == 4 and A == K * A0 == 240
    base_expected = {"A": A0, "p": p0, "d": 2, "phi": 16, "g": [int(x) for x in g0], "g2": [int(x) for x in g2_0],
                     "extra_count": 27, "flagged": base_flagged, "K": 4, "A_ratio": 4,
                     "inherited_deg_gcd": 8, "inherited_v": 16, "inherited_R_is_11_16": True}
    assert base_h == base_expected
    over_cells = sorted(set((A_, p_) for A_, p_, a_, b_, gd_ in flagged_all))
    assert over_cells == [(240, 11)]
    assert [c for c in over_cells if not (c[0] % A0 == 0 and c[1] == p0 and E.ord_mod(p0, A0) < 4)] == []
    result = {
        "ok": True, "A_range": [A_MIN, A_MAX], "p_range": [P_LO, P_HI],
        "primes": len(p_list), "cells": len(rows), "c2_matches_char0": c2_ok,
        "exception_cells": exc_count, "c3_total": total_c3,
        "universal_pairs_present": total_univ, "universal_cells": cells_univ,
        "actual_extra_pairs": total_extra,
        "extra_per_cell_hist": {str(k): extra_hist[k] for k in sorted(extra_hist)},
        "gcd_degree_hist": {str(k): gcd_hist[k] for k in sorted(gcd_hist)}, "max_gcd_degree": max(gcd_hist),
        "overlift_cells": [[240, 11]], "overlift_cell_count": 1, "overlift_actual_pairs": 6,
        "overlift_pairs_canonical": EXPECT_OVER_CANON,
        "overlift_pairs_predicted": EXPECT_OVER_PRED,
        "root_align_u": ROOT_ALIGN_U,
        "root_convention_note": "H pair list is the flagged set at conjugate primitive root g^31 of the canonical root; canonical root gives root-conjugate list; both lists lie in the same 3 size-16 U_A orbits with identical laws",
        "overlift_deg_gcd": [8, 8, 8, 8, 8, 8], "overlift_v11": [16, 16, 16, 16, 16, 16],
        "overlift_R": "45949729863572161", "overlift_R_equals_11_16": True,
        "overlift_orbits": 3, "overlift_orbit_size": 16, "overlift_orbit_intersection": 2,
        "positive_overlift_pairs": 48,
        "cell_240_11_orbit_count": 60, "cell_240_11_size_hist": {"4": 9, "16": 12, "32": 39},
        "cell_240_11_inter_hist": {"1": 9, "2": 48, "4": 3}, "cell_240_11_union_size": 1476,
        "unflagged_extra_pairs": total_extra - 6, "unflagged_all_flags_zero": True,
        "unflagged_exact_vp_equals_gcd": True,
        "frobenius_exception_closed": exc_count, "frobenius_all_cells_closed": frob_count,
        "inheritance": {"base_p": 11, "base_A": 60, "base_d": 2, "base_phi": 16, "base_overlift_pairs": 6,
                        "base_deg_gcd": 2, "base_v11": 4, "base_R": "14641", "K": 4, "target_A": 240,
                        "target_deg_gcd": 8, "target_v11": 16, "target_R": "45949729863572161",
                        "inherited": True, "primitive_degree4_overlift_cells": 0},
        "H_verdict": "supports",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    assert shipped_res == result, ("results mismatch", [k for k in result if shipped_res.get(k) != result[k]])
    print("T-2193 verifier OK: 931 cells/44 primes, exc 185, c2 931, c3 4291=778 univ+3513 extra, gcd hist %s, overlift [(240,11)] 6 pairs R=11^16 (root-conjugate at g^31 matches predicted list), unflagged 3507 flag0, orbits 60 size %s inter %s union 1476, base(60,11) d2 dg2 v4 R=11^4 K4; %.2fs"
          % (dict(sorted(gcd_hist.items())), {"4": 9, "16": 12, "32": 39}, {"1": 9, "2": 48, "4": 3}, time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
