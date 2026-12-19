#!/usr/bin/env python3
"""T-2085 producer: degree-of-gcd law for p-adic valuations of cyclotomic fold resultants.
Stdlib only.  Reads upstream exceptions JSONs as data only (no peer code executed).
Writes rows_s3.json, exceptions_s3.json, results_t2085.json and prints ECDLP_RESULT_JSON."""
import json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

UPSTREAM = [("2059", "t2059_exceptions.json"), ("2069", "t2069_exceptions.json")]


def check_upstream():
    cells = 0
    actual_total = 0
    pos_total = 0
    bad_res = bad_vp = 0
    law_actual = law_pos = 0
    mism_actual = []
    mism_pos = []
    hist_actual = Counter()
    hist_pos = Counter()
    sat_bad = []
    nonuniv_resultant_values = []
    for tag, fn in UPSTREAM:
        ex = json.load(open(os.path.join(HERE, fn), encoding="utf-8"))
        rcache = {}
        for c in ex["entries"]:
            cells += 1
            A, p = c["A"], c["p"]
            assert A % p != 0, (A, p)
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
        "cells": cells,
        "actual_total": actual_total,
        "pos_total": pos_total,
        "law_actual": law_actual,
        "law_pos": law_pos,
        "mism_actual": mism_actual,
        "mism_pos": mism_pos,
        "hist_actual": {str(k): hist_actual[k] for k in sorted(hist_actual)},
        "hist_pos": {str(k): hist_pos[k] for k in sorted(hist_pos)},
        "sat_bad": sat_bad,
        "bad_res": bad_res,
        "bad_vp": bad_vp,
    }


def census_s3():
    rows = []
    entries = []
    exc_sets = {}
    deg_counts = Counter()
    hist_actual = Counter()
    hist_pos = Counter()
    max_vp_cells = []
    maxvp_gcd_mismatch = []
    law_actual = law_pos = 0
    mism_actual = []
    mism_pos = []
    actual_total = pos_total = 0
    sat_bad = []
    nonsquarefree = []
    vp_gt_gcd = []
    for A in E.S3:
        RA = E.resultants_table(A)
        zero = sorted(k for k, v in RA.items() if v == 0)
        exp_zero = sorted([(A // 3, A // 3), (2 * A // 3, 2 * A // 3)]) if A % 3 == 0 else []
        assert zero == exp_zero, (A, zero)
        pred3 = 2 if A % 3 == 0 else 0
        normp = sorted(set(q for v in RA.values() if v != 0 for q in E.prime_divisors(v)))
        pred_exc = sorted(q for q in E.P_SMALL if A % q != 0 and q in normp)
        exc_actual_primes = []
        for p in E.P_SMALL:
            if A % p == 0:
                continue
            d = E.ord_mod(p, A)
            deg_counts[d] += 1
            f = E.find_irreducible(d, p)
            g = E.find_root(A, p, f)
            assert E.exact_order(g, A, f, p)
            mu = []
            cur = [1]
            for _ in range(A):
                mu.append(cur)
                cur = E.pmulmod(cur, g, f, p)
            assert cur == [1] and len(set(tuple(x) for x in mu)) == A
            # closure: mu[i]*g == mu[i+1] (hence mu[i]*mu[j]==mu[(i+j) mod A] by induction)
            one_t = tuple(mu[0])
            mu_t = [tuple(x) for x in mu]
            assert one_t == (1,)
            for i in range(A - 1):
                assert tuple(E.pmulmod(mu[i], g, f, p)) == mu_t[i + 1], ("closure-step", A, p, i)
            assert tuple(E.pmulmod(mu[A - 1], g, f, p)) == one_t, ("closure-wrap", A, p)
            # inverse closure: mu[i]*mu[-i mod A] == 1 for all i
            for i in range(A):
                assert tuple(E.pmulmod(mu[i], mu[(-i) % A], f, p)) == one_t, ("inv", A, p, i)
            minus_one = tuple([p - 1])
            assert (minus_one in set(mu_t)) == (A % 2 == 0)
            c2 = 1 if (minus_one in set(mu_t)) else 0
            c3 = E.close3_fast(mu, f, p)
            extra = sorted(pr for pr in c3 if RA[pr] != 0)
            is_exc = 1 if extra else 0
            if extra:
                exc_actual_primes.append(p)
                pos = sorted((a, b) for a in range(A) for b in range(A)
                             if RA[(a, b)] != 0 and RA[(a, b)] % p == 0)
                units = [k for k in range(1, A) if math.gcd(k, A) == 1]
                sat = set(((k * a) % A, (k * b) % A) for (a, b) in extra for k in units)
                if sat != set(pos):
                    sat_bad.append([A, p, len(sat), len(pos)])
                pairs_ship = []
                vps_a = []
                vps_p = []
                gds_p = []
                for (a, b) in extra:
                    r = RA[(a, b)]
                    v = E.vp(r, p)
                    gd = E.gcd_degree(A, p, a, b)
                    pairs_ship.append([a, b, str(r), v, gd])
                    hist_actual[v] += 1
                    actual_total += 1
                    if v == gd:
                        law_actual += 1
                    else:
                        mism_actual.append([A, p, a, b, str(r), v, gd])
                    if v > gd:
                        vp_gt_gcd.append([A, p, a, b, str(r), v, gd])
                for (a, b) in pos:
                    r = RA[(a, b)]
                    v = E.vp(r, p)
                    gd = E.gcd_degree(A, p, a, b)
                    vps_p.append(v)
                    gds_p.append(gd)
                    hist_pos[v] += 1
                    pos_total += 1
                    if v == gd:
                        law_pos += 1
                    else:
                        mism_pos.append([A, p, a, b, str(r), v, gd])
                    if v > gd:
                        vp_gt_gcd.append([A, p, a, b, str(r), v, gd])
                entry = {
                    "A": A, "p": p, "d": d, "c3": len(c3), "pred3": pred3,
                    "extra_count": len(extra), "pos_count": len(pos),
                    "max_vp": max(vps_p), "max_gd": max(gds_p), "sat_ok": sat == set(pos),
                    "pairs": pairs_ship,
                }
                entries.append(entry)
                max_vp_cells.append([A, p, max(vps_p)])
                if max(vps_p) != max(gds_p):
                    maxvp_gcd_mismatch.append([A, p, max(vps_p), max(gds_p)])
            rows.append([p, A, d, None if f is None else [int(x) for x in f], [int(x) for x in g], c2, len(c3), is_exc])
        exc_sets[str(A)] = sorted(exc_actual_primes)
        assert sorted(exc_actual_primes) == pred_exc, (A, exc_actual_primes, pred_exc)
    return {
        "rows": rows, "entries": entries, "exc_sets": exc_sets,
        "deg_counts": {str(k): deg_counts[k] for k in sorted(deg_counts)},
        "actual_total": actual_total, "pos_total": pos_total,
        "law_actual": law_actual, "law_pos": law_pos,
        "mism_actual": mism_actual, "mism_pos": mism_pos,
        "hist_actual": {str(k): hist_actual[k] for k in sorted(hist_actual)},
        "hist_pos": {str(k): hist_pos[k] for k in sorted(hist_pos)},
        "sat_bad": sat_bad, "max_vp_cells": sorted(max_vp_cells),
        "maxvp_gcd_mismatch": maxvp_gcd_mismatch, "vp_gt_gcd": vp_gt_gcd,
        "nonsquarefree": nonsquarefree,
    }


def main():
    outdir = HERE if len(sys.argv) < 2 else sys.argv[1]
    t0 = time.time()
    up = check_upstream()
    t1 = time.time()
    s3 = census_s3()
    t2 = time.time()
    degenerate = sorted([A, p] for A in E.S3 for p in E.P_SMALL if A % p == 0)
    max_deg = max(int(k) for k in s3["deg_counts"])
    Fp_cells = s3["deg_counts"].get("1", 0)
    cells = len(s3["rows"])
    ext_cells = cells - Fp_cells

    with open(os.path.join(outdir, "rows_s3.json"), "w", encoding="utf-8") as fh:
        json.dump({
            "schema": "ecdlp.t2085.s3rows/1", "orders": E.S3, "p_min": 5, "p_max": 200,
            "excluded_degenerate_p_div_A": degenerate,
            "cols": ["p", "A", "d", "mod_poly", "g", "c2", "c3", "is_exception"],
            "rows": s3["rows"],
        }, fh, separators=(",", ":"), sort_keys=True)
    with open(os.path.join(outdir, "exceptions_s3.json"), "w", encoding="utf-8") as fh:
        json.dump({
            "schema": "ecdlp.t2085.exceptions_s3/1",
            "note": "pairs [a,b,resultant_string,v_p,deg_gcd] are actual non-universal close3 extra pairs; all positive-valuation pairs are re-derived by the verifier",
            "entries": s3["entries"],
            "summary": {
                "cells": cells, "exception_cells": len(s3["entries"]),
                "actual_extra_pairs": s3["actual_total"], "positive_valuation_pairs": s3["pos_total"],
                "law_actual_ok": s3["law_actual"], "law_pos_ok": s3["law_pos"],
                "vp_hist_actual": s3["hist_actual"], "vp_hist_pos": s3["hist_pos"],
                "max_vp_cells": s3["max_vp_cells"],
            },
        }, fh, separators=(",", ":"), sort_keys=True)

    existing_ok = (up["bad_res"] == 0 and up["bad_vp"] == 0 and up["law_actual"] == up["actual_total"]
                   and up["law_pos"] == up["pos_total"] and not up["sat_bad"])
    s3_ok = (s3["law_actual"] == s3["actual_total"] and s3["law_pos"] == s3["pos_total"]
             and not s3["sat_bad"] and not s3["maxvp_gcd_mismatch"] and not s3["vp_gt_gcd"])
    H_holds = existing_ok and s3_ok
    result = {
        "ok": True,
        "existing_cells": up["cells"],
        "existing_actual_pairs": up["actual_total"],
        "existing_resultant_matches": up["actual_total"] - up["bad_res"],
        "existing_vp_matches": up["actual_total"] - up["bad_vp"],
        "existing_law_actual_ok": up["law_actual"],
        "existing_actual_mismatches": len(up["mism_actual"]),
        "existing_pos_pairs": up["pos_total"],
        "existing_law_pos_ok": up["law_pos"],
        "existing_pos_mismatches": len(up["mism_pos"]),
        "existing_vp_hist_actual": up["hist_actual"],
        "existing_sat_ok": not up["sat_bad"],
        "S3_orders": E.S3,
        "S3_cells": cells,
        "S3_Fp_cells": Fp_cells,
        "S3_ext_cells": ext_cells,
        "S3_max_degree": max_deg,
        "S3_degree_hist": s3["deg_counts"],
        "S3_excluded_p_div_A": degenerate,
        "S3_exception_cells": len(s3["entries"]),
        "S3_exception_sets": s3["exc_sets"],
        "S3_actual_extra_pairs": s3["actual_total"],
        "S3_law_actual_ok": s3["law_actual"],
        "S3_actual_mismatches": len(s3["mism_actual"]),
        "S3_pos_pairs": s3["pos_total"],
        "S3_law_pos_ok": s3["law_pos"],
        "S3_pos_mismatches": len(s3["mism_pos"]),
        "S3_vp_hist_actual": s3["hist_actual"],
        "S3_vp_hist_pos": s3["hist_pos"],
        "S3_max_vp_equals_max_gcd_cells": len(s3["max_vp_cells"]) - len(s3["maxvp_gcd_mismatch"]),
        "S3_max_vp_cells": s3["max_vp_cells"],
        "S3_saturation_ok": not s3["sat_bad"],
        "combined_actual_pairs": up["actual_total"] + s3["actual_total"],
        "combined_law_actual_ok": up["law_actual"] + s3["law_actual"],
        "vp_gt_gcd_counterexamples": s3["vp_gt_gcd"],
        "nonsquarefree_common_root_cells": s3["nonsquarefree"],
        "H_verdict": "supports" if H_holds else "refutes",
        "no_peer_code_executed": True,
        "no_sub_sqrt_claim": True,
        "producer_seconds": round(t2 - t0, 1),
    }
    with open(os.path.join(outdir, "results_t2085.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
    print("T-2085 producer: upstream %d cells/%d actual/%d pos law %d/%d; S3 %d cells/%d exc/%d actual/%d pos law %d/%d; H=%s; %.1fs (up %.1fs, s3 %.1fs)"
          % (up["cells"], up["actual_total"], up["pos_total"], up["law_actual"], up["law_pos"],
             cells, len(s3["entries"]), s3["actual_total"], s3["pos_total"], s3["law_actual"], s3["law_pos"],
             result["H_verdict"], t2 - t0, t1 - t0, t2 - t1))
    # compact expected without timing field
    compact = {k: v for k, v in result.items() if k != "producer_seconds"}
    print("ECDLP_RESULT_JSON: " + json.dumps(compact, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
