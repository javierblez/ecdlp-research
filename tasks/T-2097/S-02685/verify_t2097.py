#!/usr/bin/env python3
"""T-2097 stdlib verifier: re-checks S3 big-prime exception cells and the degree-of-gcd
valuation law from shipped big_rows.json / big_exceptions.json.  Deterministic, <120 s.
Last stdout line: ECDLP_RESULT_JSON: {...} (<6 KB) matching reproduce.expected."""
import json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

CONTROL = [211, 223, 227, 229, 233]
SMALL_MR = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime64(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in SMALL_MR:
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


def main():
    t0 = time.time()
    shipped = json.load(open(os.path.join(HERE, "big_rows.json"), encoding="utf-8"))
    sexc = json.load(open(os.path.join(HERE, "big_exceptions.json"), encoding="utf-8"))
    assert shipped["schema"] == "ecdlp.t2097.bigrows/1"
    assert shipped["orders"] == E.S3
    assert shipped["control_primes"] == CONTROL
    assert shipped["cols"] == ["p", "A", "d", "mod_poly", "g", "c2", "c3", "is_exception"]
    assert sexc["schema"] == "ecdlp.t2097.bigexc/1"
    rows = shipped["rows"]; entries = sexc["entries"]

    RT = {}; zero = {}; normp = {}; bigp = {}; fmap_all = {}
    for A in E.S3:
        R = E.resultants_table(A)
        RT[A] = R
        vset = set(v for v in R.values() if v != 0)
        fmap_all[A] = {v: E.prime_divisors(v) for v in vset}
        ps = sorted(set(q for v in vset for q in fmap_all[A][v]))
        assert all(is_prime64(q) for q in ps), A
        # completeness: every nonzero resultant fully divides out over ps
        for v in vset:
            x = abs(v)
            for q in ps:
                while x % q == 0: x //= q
            assert x == 1, (A, v, x)
        for q in ps:
            assert any(v % q == 0 for v in vset), (A, q)
        normp[str(A)] = ps
        zp = sorted(k for k, v in R.items() if v == 0)
        exp_z = sorted([(A // 3, A // 3), (2 * A // 3, 2 * A // 3)]) if A % 3 == 0 else []
        assert zp == exp_z
        zero[str(A)] = [list(x) for x in zp]
        bigp[str(A)] = [q for q in ps if q > 200]
    assert shipped["norm_primes_all"] == normp
    assert shipped["big_primes_by_A"] == bigp
    assert shipped["zero_pairs_by_A"] == zero
    expected_cells = set((A, p) for A in E.S3 for p in bigp[str(A)])
    assert len(expected_cells) == len(rows) == len(entries) == 59
    ent_by = {(e["A"], e["p"]): e for e in entries}
    assert len(ent_by) == 59 and set(ent_by) == expected_cells

    hist_actual = Counter(); hist_pos = Counter()
    law_actual = law_pos = 0
    actual_total = pos_total = 0
    mism_actual = []; mism_pos = []
    max_vp_cells = []
    universal_cells = 0; universal_pairs = 0; other_zero = []
    seen = set()
    for row in rows:
        assert len(row) == 8
        p, A, d, f, g, c2, c3s, is_exc = row
        assert (A, p) in expected_cells and (A, p) not in seen
        seen.add((A, p))
        assert p > 200 and is_prime64(p) and A % p != 0
        d_exp = 1 if (p - 1) % A == 0 else E.ord_mod(p, A)
        assert d == d_exp, (A, p, d, d_exp)
        if d == 1:
            assert f is None
        else:
            assert f is not None and len(f) == d + 1 and f[-1] == 1 and E.is_irreducible(f, p), (A, p, d)
        assert g is not None and len(g) <= max(1, d) and E.exact_order(g, A, f, p), (A, p)
        mu = []; cur = [1]
        for _ in range(A):
            mu.append(cur); cur = E.pmulmod(cur, g, f, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A
        mu_t = [tuple(x) for x in mu]; one_t = (1,)
        assert mu_t[0] == one_t
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, f, p)) == mu_t[i + 1], (A, p, "closure")
        assert tuple(E.pmulmod(mu[A - 1], g, f, p)) == one_t
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], f, p)) == one_t, (A, p, "inv")
        minus_one = tuple([p - 1])
        assert (minus_one in set(mu_t)) == (A % 2 == 0)
        pred2 = 1 if A % 2 == 0 else 0; pred3 = 2 if A % 3 == 0 else 0
        assert c2 == pred2
        c3 = sorted(set(E.close3_fast(mu, f, p)))
        assert len(c3) == c3s
        extra = sorted(pr for pr in c3 if RT[A][pr] != 0)
        assert bool(is_exc) and len(extra) > 0
        e = ent_by[(A, p)]
        assert e["d"] == d and e["c2"] == pred2 and e["pred2"] == pred2 and e["c3"] == len(c3) and e["pred3"] == pred3
        assert e["extra_count"] == len(extra)
        # universal pairs
        uni = sorted(pr for pr in c3 if RT[A][pr] == 0)
        zp = [tuple(x) for x in zero[str(A)]]
        assert uni == zp
        if zp:
            universal_cells += 1; universal_pairs += len(uni)
        # shipped pairs: all actual close3 pairs
        assert len(e["pairs"]) == len(c3)
        pmap = {}
        for rec in e["pairs"]:
            a, b, r_str, v, gd, univ = rec
            pmap[(a, b)] = rec
            r = RT[A][(a, b)]
            gd_c = E.gcd_degree(A, p, a, b)
            if univ:
                assert r == 0 and r_str == "0" and v is None and gd == gd_c and (a, b) in zp
            else:
                vv = E.vp(r, p)
                assert r_str == str(r) and v == vv and gd == gd_c
                if vv == gd:
                    law_actual += 1
                else:
                    mism_actual.append([A, p, a, b, str(r), vv, gd])
        assert set(pmap) == set(c3)
        for (a, b) in extra:
            r = RT[A][(a, b)]; hist_actual[E.vp(r, p)] += 1; actual_total += 1
        # positive-valuation pairs and saturation
        pos = sorted((a, b) for a in range(A) for b in range(A) if RT[A][(a, b)] != 0 and RT[A][(a, b)] % p == 0)
        assert e["pos_count"] == len(pos)
        units = [k for k in range(1, A) if math.gcd(k, A) == 1]
        sat = set(((k * a) % A, (k * b) % A) for (a, b) in extra for k in units)
        assert sat == set(pos) and e["sat_ok"] is True
        vps = []; gds = []
        for (a, b) in pos:
            r = RT[A][(a, b)]; v = E.vp(r, p); gd = E.gcd_degree(A, p, a, b)
            hist_pos[v] += 1; pos_total += 1; vps.append(v); gds.append(gd)
            if v == gd:
                law_pos += 1
            else:
                mism_pos.append([A, p, a, b, str(r), v, gd])
        assert e["max_vp"] == max(vps) and e["max_gd"] == max(gds) and max(vps) == max(gds)
        max_vp_cells.append([A, p, max(vps)])
    assert seen == expected_cells
    max_vp_cells.sort()

    # phantom / missed
    phantom = [e["A"] for e in entries if e["extra_count"] <= 0]
    missed = []
    for e in entries:
        A = e["A"]
        for a, b, r_str, v, gd, univ in e["pairs"]:
            if univ: continue
            r = int(r_str)
            for q in fmap_all[A][r]:
                if q > 200 and q not in bigp[str(A)]:
                    missed.append([A, e["p"], a, b, q])
    control_hits = []
    for c in CONTROL:
        for A in E.S3:
            if c in normp[str(A)]:
                control_hits.append([A, c])
    control_hits.sort()
    clean = [c for c in CONTROL if all(c not in normp[str(A)] for A in E.S3)]
    unclean = [c for c in CONTROL if c not in clean]
    p1 = (not phantom and not missed and all(e["extra_count"] > 0 for e in entries))
    p2 = (law_actual == actual_total and law_pos == pos_total and not mism_actual and not mism_pos)
    p3 = (len(control_hits) == 0)
    H_holds = p1 and p2 and p3
    cnt = Counter(e["A"] for e in entries)
    result = {
        "ok": True,
        "orders": E.S3,
        "big_prime_count_distinct": len(set(q for A in E.S3 for q in bigp[str(A)])),
        "big_cells": len(rows),
        "big_cells_by_A": {str(A): cnt.get(A, 0) for A in E.S3},
        "big_sets_per_A": bigp,
        "norm_primes_all": normp,
        "actual_extra_pairs": actual_total,
        "actual_close3_pairs_total": actual_total + universal_pairs,
        "universal_cells": universal_cells,
        "universal_pairs_present": universal_pairs,
        "no_other_zero_resultant_pairs": True,
        "pos_pairs": pos_total,
        "law_actual_ok": law_actual,
        "law_pos_ok": law_pos,
        "actual_mismatches": len(mism_actual),
        "pos_mismatches": len(mism_pos),
        "vp_hist_actual": {str(k): hist_actual[k] for k in sorted(hist_actual)},
        "vp_hist_pos": {str(k): hist_pos[k] for k in sorted(hist_pos)},
        "max_vp_cells": max_vp_cells,
        "max_vp_ge2_cells": [x for x in max_vp_cells if x[2] >= 2],
        "phantom_big_divisors": phantom,
        "missed_big_divisors": missed,
        "control_primes": CONTROL,
        "control_resultant_hits": control_hits,
        "control_clean_primes": clean,
        "control_unclean_primes": unclean,
        "P1_no_phantom_or_missed_verdict": "supports" if p1 else "refutes",
        "P2_degree_of_gcd_law_verdict": "supports" if p2 else "refutes",
        "P3_control_primes_clean_verdict": "supports" if p3 else "refutes",
        "H_verdict": "supports" if H_holds else "refutes",
        "no_peer_code_executed": True,
        "no_sub_sqrt_claim": True,
    }
    print("T-2097 verifier OK: %d big cells, actual %d + pos %d law %d/%d; universal cells %d; control hits %s; P1=%s P2=%s P3=%s H=%s; %.1fs"
          % (len(rows), actual_total, pos_total, law_actual, law_pos, universal_cells, control_hits,
             result["P1_no_phantom_or_missed_verdict"], result["P2_degree_of_gcd_law_verdict"],
             result["P3_control_primes_clean_verdict"], result["H_verdict"], time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
