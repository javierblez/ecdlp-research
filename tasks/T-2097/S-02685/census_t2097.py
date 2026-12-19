#!/usr/bin/env python3
"""T-2097 producer: big-prime exception cells and degree-of-gcd valuation law for
S3 fold orders {38,40,42,44,45,48,50}.  Stdlib only.  Writes big_rows.json,
big_exceptions.json, results_t2097.json and prints ECDLP_RESULT_JSON (<6 KB)."""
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


def factor_complete(n):
    """Complete list of prime divisors of |n| via Miller-Rabin + trial division; certified prime."""
    n = abs(n)
    if n <= 1:
        return []
    if is_prime64(n):
        return [n]
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            assert is_prime64(d)
            out.append(d)
            while n % d == 0: n //= d
            if n > 1 and is_prime64(n):
                out.append(n)
                n = 1
                break
        d += 1 if d == 2 else 2
    if n > 1:
        assert is_prime64(n)
        out.append(n)
    return sorted(out)


def census_big():
    rows = []
    entries = []
    norm_primes = {}
    big_primes_by_A = {}
    zero_pairs_by_A = {}
    hist_actual = Counter(); hist_pos = Counter()
    law_actual_ok = law_pos_ok = 0
    mism_actual = []; mism_pos = []
    actual_total = pos_total = 0
    max_vp_cells = []
    universal_cells = 0; universal_pairs_present = 0; other_zero_pairs = []
    for A in E.S3:
        RA = E.resultants_table(A)
        nonzero_vals = [v for v in RA.values() if v != 0]
        vset = set(nonzero_vals)
        fmap = {v: factor_complete(v) for v in vset}
        ps = set()
        for v in vset:
            ps.update(fmap[v])
        normp = sorted(ps)
        assert all(is_prime64(q) for q in normp)
        # completeness check: every nonzero resultant factors over normp
        for v in vset:
            x = abs(v)
            for q in normp:
                while x % q == 0: x //= q
            assert x == 1, (A, v, x)
        # every listed prime actually occurs in some resultant
        for q in normp:
            assert any(v % q == 0 for v in vset), (A, q)
        norm_primes[str(A)] = normp
        zp = sorted(k for k, v in RA.items() if v == 0)
        exp_z = sorted([(A // 3, A // 3), (2 * A // 3, 2 * A // 3)]) if A % 3 == 0 else []
        assert zp == exp_z, (A, zp)
        zero_pairs_by_A[str(A)] = [list(x) for x in zp]
        big = [q for q in normp if q > 200]
        big_primes_by_A[str(A)] = big
        pred2 = 1 if A % 2 == 0 else 0
        pred3 = 2 if A % 3 == 0 else 0
        for p in big:
            assert is_prime64(p) and p > 200 and A % p != 0
            d = 1 if (p - 1) % A == 0 else E.ord_mod(p, A)
            f = E.find_irreducible(d, p)
            g = E.find_root(A, p, f)
            assert E.exact_order(g, A, f, p)
            mu = []; cur = [1]
            for _ in range(A):
                mu.append(cur); cur = E.pmulmod(cur, g, f, p)
            assert cur == [1] and len(set(tuple(x) for x in mu)) == A
            mu_t = [tuple(x) for x in mu]; one_t = (1,)
            assert mu_t[0] == one_t
            for i in range(A - 1):
                assert tuple(E.pmulmod(mu[i], g, f, p)) == mu_t[i + 1]
            assert tuple(E.pmulmod(mu[A - 1], g, f, p)) == one_t
            for i in range(A):
                assert tuple(E.pmulmod(mu[i], mu[(-i) % A], f, p)) == one_t
            minus_one = tuple([p - 1])
            assert (minus_one in set(mu_t)) == (A % 2 == 0)
            c2 = 1 if A % 2 == 0 else 0
            c3 = E.close3_fast(mu, f, p)
            extra = sorted(pr for pr in c3 if RA[pr] != 0)
            pos = sorted((a, b) for a in range(A) for b in range(A) if RA[(a, b)] != 0 and RA[(a, b)] % p == 0)
            units = [k for k in range(1, A) if math.gcd(k, A) == 1]
            sat = set(((k * a) % A, (k * b) % A) for (a, b) in extra for k in units)
            assert sat == set(pos), (A, p)
            assert len(extra) > 0
            # universal pairs and zero-resultant structure inside this cell
            uni_actual = [pr for pr in c3 if RA[pr] == 0]
            if zp:
                assert sorted(uni_actual) == zp, (A, p, uni_actual, zp)
                universal_cells += 1
                universal_pairs_present += len(uni_actual)
            else:
                assert not uni_actual
            # any other zero-resultant pairs? none by zp check
            pairs_ship = []
            all_c3 = sorted(set(c3))
            if len(all_c3) != len(c3):
                other_zero_pairs.append([A, p, "duplicate c3"])
            for (a, b) in all_c3:
                r = RA[(a, b)]
                gd = E.gcd_degree(A, p, a, b)
                if r == 0:
                    assert (a, b) in zp
                    pairs_ship.append([a, b, "0", None, gd, 1])
                else:
                    v = E.vp(r, p)
                    pairs_ship.append([a, b, str(r), v, gd, 0])
            vps_a = []
            for (a, b) in extra:
                r = RA[(a, b)]; v = E.vp(r, p); gd = E.gcd_degree(A, p, a, b)
                vps_a.append(v); hist_actual[v] += 1; actual_total += 1
                if v == gd: law_actual_ok += 1
                else: mism_actual.append([A, p, a, b, str(r), v, gd])
            vps_p = []; gds_p = []
            for (a, b) in pos:
                r = RA[(a, b)]; v = E.vp(r, p); gd = E.gcd_degree(A, p, a, b)
                vps_p.append(v); gds_p.append(gd); hist_pos[v] += 1; pos_total += 1
                if v == gd: law_pos_ok += 1
                else: mism_pos.append([A, p, a, b, str(r), v, gd])
            entry = {"A": A, "p": p, "d": d, "c2": c2, "pred2": pred2, "c3": len(c3), "pred3": pred3,
                     "extra_count": len(extra), "pos_count": len(pos),
                     "max_vp": max(vps_p), "max_gd": max(gds_p), "sat_ok": True,
                     "pairs": pairs_ship}
            entries.append(entry)
            rows.append([p, A, d, None if f is None else [int(x) for x in f], [int(x) for x in g], c2, len(c3), 1])
            max_vp_cells.append([A, p, max(vps_p)])
    # control primes
    control_hits = []
    for c in CONTROL:
        for A in E.S3:
            if c in norm_primes[str(A)]:
                control_hits.append([A, c])
    control_hits.sort()
    clean_controls = [c for c in CONTROL if all(c not in norm_primes[str(A)] for A in E.S3)]
    unclean_controls = [c for c in CONTROL if c not in clean_controls]
    return dict(rows=rows, entries=entries, norm_primes=norm_primes, big_primes=big_primes_by_A,
                zero_pairs=zero_pairs_by_A, hist_actual={str(k): hist_actual[k] for k in sorted(hist_actual)},
                hist_pos={str(k): hist_pos[k] for k in sorted(hist_pos)},
                law_actual_ok=law_actual_ok, law_pos_ok=law_pos_ok, mism_actual=mism_actual, mism_pos=mism_pos,
                actual_total=actual_total, pos_total=pos_total, max_vp_cells=sorted(max_vp_cells),
                universal_cells=universal_cells, universal_pairs_present=universal_pairs_present,
                other_zero_pairs=other_zero_pairs, control_hits=control_hits,
                clean_controls=clean_controls, unclean_controls=unclean_controls)


def main():
    outdir = HERE if len(sys.argv) < 2 else sys.argv[1]
    t0 = time.time()
    s = census_big()
    # phantom / missed checks:
    # phantom big divisor = big prime dividing a resultant with no actual extra pair: every entry has extra_count>0 checked;
    phantom = [e for e in s["entries"] if e["extra_count"] == 0]
    # missed = actual extra pair whose resultant prime divisors >200 not in big set for A
    missed = []
    for e in s["entries"]:
        for pr in e["pairs"]:
            a, b, r_str, v, gd, univ = pr
            if univ: continue
            for q in factor_complete(int(r_str)):
                if q > 200 and q not in s["big_primes"][str(e["A"])]:
                    missed.append([e["A"], e["p"], a, b, q])
    law_ok_actual = (s["law_actual_ok"] == s["actual_total"] and not s["mism_actual"])
    law_ok_pos = (s["law_pos_ok"] == s["pos_total"] and not s["mism_pos"])
    p1 = (not phantom and not missed)
    p2 = law_ok_actual and law_ok_pos
    p3 = (len(s["control_hits"]) == 0)
    H_holds = p1 and p2 and p3
    with open(os.path.join(outdir, "big_rows.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2097.bigrows/1", "orders": E.S3, "control_primes": CONTROL,
                   "cols": ["p", "A", "d", "mod_poly", "g", "c2", "c3", "is_exception"],
                   "norm_primes_all": s["norm_primes"], "big_primes_by_A": s["big_primes"],
                   "zero_pairs_by_A": s["zero_pairs"], "rows": s["rows"]}, fh, separators=(",", ":"), sort_keys=True)
    with open(os.path.join(outdir, "big_exceptions.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2097.bigexc/1",
                   "note": "pairs [a,b,resultant_string,v_p_or_null,deg_gcd,is_universal]; universal pairs have resultant 0 and v_p null; all other pairs are non-universal actual close3 pairs",
                   "entries": s["entries"]}, fh, separators=(",", ":"), sort_keys=True)
    result = {
        "ok": True,
        "orders": E.S3,
        "big_prime_count_distinct": len(set(q for A in E.S3 for q in s["big_primes"][str(A)])),
        "big_cells": len(s["entries"]),
        "big_cells_by_A": {str(A): len(s["entries"]) for A in []},
        "big_sets_per_A": s["big_primes"],
        "norm_primes_all": s["norm_primes"],
        "actual_extra_pairs": s["actual_total"],
        "actual_close3_pairs_total": s["actual_total"] + s["universal_pairs_present"],
        "universal_cells": s["universal_cells"],
        "universal_pairs_present": s["universal_pairs_present"],
        "no_other_zero_resultant_pairs": not s["other_zero_pairs"],
        "pos_pairs": s["pos_total"],
        "law_actual_ok": s["law_actual_ok"],
        "law_pos_ok": s["law_pos_ok"],
        "actual_mismatches": len(s["mism_actual"]),
        "pos_mismatches": len(s["mism_pos"]),
        "vp_hist_actual": s["hist_actual"],
        "vp_hist_pos": s["hist_pos"],
        "max_vp_cells": s["max_vp_cells"],
        "max_vp_ge2_cells": [x for x in s["max_vp_cells"] if x[2] >= 2],
        "phantom_big_divisors": phantom,
        "missed_big_divisors": missed,
        "control_primes": CONTROL,
        "control_resultant_hits": s["control_hits"],
        "control_clean_primes": s["clean_controls"],
        "control_unclean_primes": s["unclean_controls"],
        "P1_no_phantom_or_missed_verdict": "supports" if p1 else "refutes",
        "P2_degree_of_gcd_law_verdict": "supports" if p2 else "refutes",
        "P3_control_primes_clean_verdict": "supports" if p3 else "refutes",
        "H_verdict": "supports" if H_holds else "refutes",
        "no_peer_code_executed": True,
        "no_sub_sqrt_claim": True,
    }
    # fix big_cells_by_A
    from collections import Counter as C2
    cnt = C2(e["A"] for e in s["entries"])
    result["big_cells_by_A"] = {str(A): cnt.get(A, 0) for A in E.S3}
    with open(os.path.join(outdir, "results_t2097.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
    print("T-2097 producer: big cells %d, actual %d, pos %d, law %d/%d & %d/%d, universal cells %d pairs %d, controls hits %s, verdicts P1=%s P2=%s P3=%s H=%s, %.1fs"
          % (len(s["entries"]), s["actual_total"], s["pos_total"], s["law_actual_ok"], s["actual_total"],
             s["law_pos_ok"], s["pos_total"], s["universal_cells"], s["universal_pairs_present"], s["control_hits"],
             result["P1_no_phantom_or_missed_verdict"], result["P2_degree_of_gcd_law_verdict"],
             result["P3_control_primes_clean_verdict"], result["H_verdict"], time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
