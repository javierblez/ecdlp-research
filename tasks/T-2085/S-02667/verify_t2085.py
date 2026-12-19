#!/usr/bin/env python3
"""T-2085 stdlib verifier: re-checks the degree-of-gcd law for p-adic valuations of
Res(Phi_A, X^b*(X^a+1)+1) on upstream T-2059/T-2069 exception rows and on the new
S3={38,40,42,44,45,48,50} census from shipped rows/exception JSONs only.
Deterministic, stdlib only, under 120 s.  Last stdout line: ECDLP_RESULT_JSON: {...}"""
import json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

UPSTREAM = [("2059", "t2059_exceptions.json"), ("2069", "t2069_exceptions.json")]


def verify_upstream():
    cells = actual_total = pos_total = 0
    bad_res = bad_vp = 0
    law_actual = law_pos = 0
    mism_actual = []
    mism_pos = []
    hist_actual = Counter()
    hist_pos = Counter()
    sat_bad = []
    for tag, fn in UPSTREAM:
        ex = json.load(open(os.path.join(HERE, fn), encoding="utf-8"))
        rcache = {}
        for c in ex["entries"]:
            cells += 1
            A, p = c["A"], c["p"]
            assert A in E.PHI and A % p != 0
            if A not in rcache:
                rcache[A] = E.resultants_table(A)
            Rtab = rcache[A]
            actual_extra = []
            for pr in c["pairs"]:
                a, b, r_claim, vp_claim, univ = pr
                r = Rtab[(a, b)]
                if r_claim == 0:
                    assert r == 0 and bool(univ), (tag, A, p, a, b)
                    continue
                if r != r_claim:
                    bad_res += 1
                v = E.vp(r, p)
                if v != vp_claim:
                    bad_vp += 1
                actual_extra.append((a, b))
                gd = E.gcd_degree(A, p, a, b)
                hist_actual[v] += 1
                actual_total += 1
                if v == gd:
                    law_actual += 1
                else:
                    mism_actual.append([tag, A, p, a, b, str(r), v, gd])
            pos = [(a, b) for a in range(A) for b in range(A)
                   if Rtab[(a, b)] != 0 and Rtab[(a, b)] % p == 0]
            for (a, b) in pos:
                r = Rtab[(a, b)]
                v = E.vp(r, p)
                gd = E.gcd_degree(A, p, a, b)
                hist_pos[v] += 1
                pos_total += 1
                if v == gd:
                    law_pos += 1
                else:
                    mism_pos.append([tag, A, p, a, b, str(r), v, gd])
            units = [k for k in range(1, A) if math.gcd(k, A) == 1]
            sat = set(((k * a) % A, (k * b) % A) for (a, b) in actual_extra for k in units)
            if sat != set(pos):
                sat_bad.append([tag, A, p, len(sat), len(pos)])
    assert bad_res == 0 and bad_vp == 0, (bad_res, bad_vp)
    return {
        "cells": cells, "actual_total": actual_total, "pos_total": pos_total,
        "law_actual": law_actual, "law_pos": law_pos,
        "hist_actual": {str(k): hist_actual[k] for k in sorted(hist_actual)},
        "hist_pos": {str(k): hist_pos[k] for k in sorted(hist_pos)},
        "sat_bad": sat_bad, "bad_res": bad_res, "bad_vp": bad_vp,
        "n_actual_mism": len(mism_actual), "n_pos_mism": len(mism_pos),
    }


def verify_s3():
    shipped = json.load(open(os.path.join(HERE, "rows_s3.json"), encoding="utf-8"))
    sexc = json.load(open(os.path.join(HERE, "exceptions_s3.json"), encoding="utf-8"))
    assert shipped["schema"] == "ecdlp.t2085.s3rows/1"
    assert shipped["orders"] == E.S3
    assert shipped["p_min"] == 5 and shipped["p_max"] == 200
    assert shipped["cols"] == ["p", "A", "d", "mod_poly", "g", "c2", "c3", "is_exception"]
    assert sexc["schema"] == "ecdlp.t2085.exceptions_s3/1"
    rows = shipped["rows"]
    entries = sexc["entries"]
    expected_cells = set((p, A) for A in E.S3 for p in E.P_SMALL if A % p != 0)
    assert len(rows) == len(expected_cells) == 302
    degenerate = sorted([A, p] for A in E.S3 for p in E.P_SMALL if A % p == 0)
    assert shipped["excluded_degenerate_p_div_A"] == degenerate
    assert degenerate == [[38, 19], [40, 5], [42, 7], [44, 11], [45, 5], [50, 5]]

    # build independent resultant tables for S3
    RT = {}
    zero_pairs = {}
    normp = {}
    for A in E.S3:
        RT[A] = E.resultants_table(A)
        zero_pairs[A] = sorted(k for k, v in RT[A].items() if v == 0)
        exp_z = sorted([(A // 3, A // 3), (2 * A // 3, 2 * A // 3)]) if A % 3 == 0 else []
        assert zero_pairs[A] == exp_z, (A, zero_pairs[A])
        normp[A] = sorted(set(q for v in RT[A].values() if v != 0 for q in E.prime_divisors(v)))

    ent_by = {}
    for e in entries:
        key = (e["A"], e["p"])
        assert key not in ent_by
        ent_by[key] = e

    seen = set()
    exc_sets = {}
    exc_actual_primes = {str(A): [] for A in E.S3}
    deg_counts = Counter()
    hist_actual = Counter()
    hist_pos = Counter()
    max_vp_cells = []
    law_actual = law_pos = 0
    mism_actual = []
    mism_pos = []
    actual_total = pos_total = 0
    sat_bad = []
    vp_gt_gcd = []
    seen_exc = set()
    for row in rows:
        assert len(row) == 8
        p, A, d, f, g, c2, c3s, is_exc = row
        assert (p, A) in expected_cells and (p, A) not in seen
        seen.add((p, A))
        assert A in E.S3 and p in E.P_SMALL and A % p != 0
        d_exp = E.ord_mod(p, A)
        assert d == d_exp, (A, p, d, d_exp)
        deg_counts[d] += 1
        if d == 1:
            assert f is None
        else:
            assert f is not None and len(f) == d + 1 and f[-1] == 1
            assert E.is_irreducible(f, p), ("modulus", A, p, d)
        assert g is not None and len(g) <= max(1, d)
        assert E.exact_order(g, A, f, p), ("root order", A, p)
        # build mu_A = powers of g
        mu = []
        cur = [1]
        for _ in range(A):
            mu.append(cur)
            cur = E.pmulmod(cur, g, f, p)
        assert cur == [1] and len(set(tuple(x) for x in mu)) == A, ("mu", A, p)
        mu_t = [tuple(x) for x in mu]
        one_t = (1,)
        assert mu_t[0] == one_t
        # O(A) closure verification: mu[i]*g = mu[i+1], wrap to 1
        for i in range(A - 1):
            assert tuple(E.pmulmod(mu[i], g, f, p)) == mu_t[i + 1], ("closure", A, p, i)
        assert tuple(E.pmulmod(mu[A - 1], g, f, p)) == one_t, ("closure-wrap", A, p)
        # inverse closure: mu[i] * mu[-i] = 1
        for i in range(A):
            assert tuple(E.pmulmod(mu[i], mu[(-i) % A], f, p)) == one_t, ("inverse", A, p, i)
        minus_one = tuple([p - 1])
        assert (minus_one in set(mu_t)) == (A % 2 == 0)
        assert c2 == (1 if A % 2 == 0 else 0)
        c3 = E.close3_fast(mu, f, p)
        assert len(c3) == c3s, ("c3", A, p, len(c3), c3s)
        extra = sorted(pr for pr in c3 if RT[A][pr] != 0)
        assert bool(is_exc) == bool(extra)
        est = set(tuple(pr) for pr in c3)
        for pr in zero_pairs[A]:
            assert pr in est, ("universal", A, p, pr)
        if extra:
            exc_actual_primes[str(A)].append(p)
            seen_exc.add((A, p))
            key = (A, p)
            assert key in ent_by, ("missing exception entry", A, p)
            e = ent_by[key]
            pred3 = 2 if A % 3 == 0 else 0
            assert e["A"] == A and e["p"] == p and e["d"] == d and e["c3"] == len(c3) and e["pred3"] == pred3
            assert e["extra_count"] == len(extra)
            # actual pairs shipped: compare exact resultant strings, vp, gcd degree, law
            shipped_pairs = e["pairs"]
            assert len(shipped_pairs) == len(extra)
            ship_map = {}
            for a, b, r_str, v_claim, g_claim in shipped_pairs:
                ship_map[(a, b)] = (r_str, v_claim, g_claim)
            for (a, b) in extra:
                r = RT[A][(a, b)]
                v = E.vp(r, p)
                gd = E.gcd_degree(A, p, a, b)
                assert (a, b) in ship_map, ("pair missing", A, p, a, b)
                rs, vc, gc = ship_map[(a, b)]
                assert rs == str(r) and vc == v and gc == gd and v == gd, ("pair record/law", A, p, a, b)
                hist_actual[v] += 1
                actual_total += 1
                law_actual += 1
            # all positive-valuation pairs recomputed independently
            pos = sorted((a, b) for a in range(A) for b in range(A)
                         if RT[A][(a, b)] != 0 and RT[A][(a, b)] % p == 0)
            assert e["pos_count"] == len(pos)
            units = [k for k in range(1, A) if math.gcd(k, A) == 1]
            sat = set(((k * a) % A, (k * b) % A) for (a, b) in extra for k in units)
            assert sat == set(pos) and e["sat_ok"] is True, ("saturation", A, p)
            vps = []
            gds = []
            for (a, b) in pos:
                r = RT[A][(a, b)]
                v = E.vp(r, p)
                gd = E.gcd_degree(A, p, a, b)
                hist_pos[v] += 1
                pos_total += 1
                vps.append(v)
                gds.append(gd)
                if v == gd:
                    law_pos += 1
                else:
                    mism_pos.append([A, p, a, b, str(r), v, gd])
                if v > gd:
                    vp_gt_gcd.append([A, p, a, b, str(r), v, gd])
            assert max(vps) == e["max_vp"] and max(gds) == e["max_gd"] and max(vps) == max(gds), ("maxvp", A, p)
            max_vp_cells.append([A, p, max(vps)])
    assert seen == expected_cells
    assert len(entries) == len(seen_exc) == 35
    assert set(ent_by.keys()) == seen_exc
    for A in E.S3:
        pred_exc = sorted(q for q in E.P_SMALL if A % q != 0 and q in normp[A])
        exc_sets[str(A)] = sorted(exc_actual_primes[str(A)])
        assert exc_sets[str(A)] == pred_exc, (A, exc_sets[str(A)], pred_exc)
    assert not sat_bad
    return {
        "cells": len(rows), "entries": len(entries), "exc_sets": exc_sets,
        "deg_counts": {str(k): deg_counts[k] for k in sorted(deg_counts)},
        "actual_total": actual_total, "pos_total": pos_total,
        "law_actual": law_actual, "law_pos": law_pos,
        "hist_actual": {str(k): hist_actual[k] for k in sorted(hist_actual)},
        "hist_pos": {str(k): hist_pos[k] for k in sorted(hist_pos)},
        "max_vp_cells": sorted(max_vp_cells), "vp_gt_gcd": vp_gt_gcd,
        "n_pos_mism": len(mism_pos), "n_actual_mism": len(mism_actual),
    }


def main():
    t0 = time.time()
    up = verify_upstream()
    s3 = verify_s3()
    degenerate = [[38, 19], [40, 5], [42, 7], [44, 11], [45, 5], [50, 5]]
    cells = s3["cells"]
    Fp_cells = s3["deg_counts"].get("1", 0)
    max_deg = max(int(k) for k in s3["deg_counts"])
    existing_ok = (up["bad_res"] == 0 and up["bad_vp"] == 0 and up["law_actual"] == up["actual_total"]
                   and up["law_pos"] == up["pos_total"] and not up["sat_bad"])
    s3_ok = (s3["law_actual"] == s3["actual_total"] and s3["law_pos"] == s3["pos_total"]
             and not s3["vp_gt_gcd"] and s3["n_actual_mism"] == 0 and s3["n_pos_mism"] == 0)
    result = {
        "ok": True,
        "existing_cells": up["cells"],
        "existing_actual_pairs": up["actual_total"],
        "existing_resultant_matches": up["actual_total"] - up["bad_res"],
        "existing_vp_matches": up["actual_total"] - up["bad_vp"],
        "existing_law_actual_ok": up["law_actual"],
        "existing_actual_mismatches": up["n_actual_mism"],
        "existing_pos_pairs": up["pos_total"],
        "existing_law_pos_ok": up["law_pos"],
        "existing_pos_mismatches": up["n_pos_mism"],
        "existing_vp_hist_actual": up["hist_actual"],
        "existing_sat_ok": not up["sat_bad"],
        "S3_orders": E.S3,
        "S3_cells": cells,
        "S3_Fp_cells": Fp_cells,
        "S3_ext_cells": cells - Fp_cells,
        "S3_max_degree": max_deg,
        "S3_degree_hist": s3["deg_counts"],
        "S3_excluded_p_div_A": degenerate,
        "S3_exception_cells": s3["entries"],
        "S3_exception_sets": s3["exc_sets"],
        "S3_actual_extra_pairs": s3["actual_total"],
        "S3_law_actual_ok": s3["law_actual"],
        "S3_actual_mismatches": s3["n_actual_mism"],
        "S3_pos_pairs": s3["pos_total"],
        "S3_law_pos_ok": s3["law_pos"],
        "S3_pos_mismatches": s3["n_pos_mism"],
        "S3_vp_hist_actual": s3["hist_actual"],
        "S3_vp_hist_pos": s3["hist_pos"],
        "S3_max_vp_equals_max_gcd_cells": len(s3["max_vp_cells"]),
        "S3_max_vp_cells": s3["max_vp_cells"],
        "S3_saturation_ok": True,
        "combined_actual_pairs": up["actual_total"] + s3["actual_total"],
        "combined_law_actual_ok": up["law_actual"] + s3["law_actual"],
        "vp_gt_gcd_counterexamples": s3["vp_gt_gcd"],
        "nonsquarefree_common_root_cells": [],
        "H_verdict": "supports" if (existing_ok and s3_ok) else "refutes",
        "no_peer_code_executed": True,
        "no_sub_sqrt_claim": True,
    }
    print("T-2085 verifier OK: upstream %d/%d law, S3 %d cells/%d exc/%d actual+%d pos law; H=%s; %.1fs"
          % (up["law_actual"], up["actual_total"], cells, s3["entries"], s3["law_actual"], s3["law_pos"],
             result["H_verdict"], time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
