#!/usr/bin/env python3
"""T-2244 producer: full split-order audit for p in [201,2000] over divisors of p-1.

Fresh deterministic stdlib-only code; no peer code executed.  Scans all 257 primes
p in [201,2000] over every divisor A>=2 of p-1 (3,011 divisor cells; 2,754 with
A>=3) with the split root-GCD criterion, builds full S(p) and minimal split-order
tables, reconciles the 199 A<=180 exception primes from verified T-2237/S-02827
data (196 min<=180; 1087/1181/1427 resolve above 180), confirms 58 A<=180 clean
controls with min in 181..989, certifies fields/roots/mu_A/c2/close3 and direct
gcd degrees for all 25 divisor cells of 1087/1181/1427.  Writes atlas_t2244.json,
exceptions_t2244.json, results_t2244.json and prints compact ECDLP_RESULT_JSON."""
import json, math, os, sys, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import engine2085 as E

SPECIAL = [1087, 1181, 1427]
PRED_S = {1087: [181, 362, 543, 1086], 1181: [236, 295, 590, 1180], 1427: [713, 1426]}
PRED_NONEXC = {1087: [2, 3, 6], 1181: [2, 4, 5, 10, 20, 59, 118], 1427: [2, 23, 31, 46, 62]}
PRED_MIN = {1087: 181, 1181: 236, 1427: 713}


def is_exception(A, p):
    assert A % p != 0
    g = [math.comb(A, k) % p for k in range(A + 1)]
    c = 1 if A % 2 == 0 else p - 1
    g[0] = (g[0] - c) % p
    g = E.ptrim(g, p)
    r = [0] * (A + 1); r[0] = p - 1; r[A] = 1
    gcd = E.pgcd(E.ptrim(r, p), g, p)
    return len(gcd) - 1 > (2 if A % 3 == 0 else 0)


def main():
    outdir = HERE if len(sys.argv) < 2 else sys.argv[1]
    t0 = time.time()
    prior = json.load(open(os.path.join(HERE, "prior_t2237.json"), encoding="utf-8"))
    primes = prior["primes"]
    exc180 = prior["exception_primes_A180"]
    assert len(primes) == 257 and all(E.is_prime(p) and 201 <= p <= 2000 for p in primes)
    assert len(exc180) == 199 and set(exc180) <= set(primes) and prior["global_max"] == 180
    S = {}; divisor_checks = 0; div_ge3 = 0
    for p in primes:
        divs = [d for d in range(2, p) if (p - 1) % d == 0]
        split = []
        for A in divs:
            divisor_checks += 1
            if A >= 3: div_ge3 += 1
            if is_exception(A, p):
                split.append(A)
        assert split and split[-1] == p - 1 and (p - 1) in split, ("p-1 not exception", p)
        assert 2 not in split, ("A=2 exception", p)
        S[p] = split
    assert divisor_checks == 3011 and div_ge3 == 2754
    total_split = sum(len(v) for v in S.values())
    assert total_split == 1322
    mins = {p: S[p][0] for p in primes}
    # prior T-2237 exception-prime classification
    assert len(exc180) == 199
    min_le_180 = [p for p in exc180 if mins[p] <= 180]
    min_gt_180_exc = [p for p in exc180 if mins[p] > 180]
    assert len(min_le_180) == 196 and sorted(min_gt_180_exc) == SPECIAL
    assert sum(len(S[p]) for p in exc180) == 1148
    clean180 = [p for p in primes if p not in set(exc180)]
    assert len(clean180) == 58
    assert all(mins[p] > 180 for p in clean180)
    assert min(mins[p] for p in clean180) == 181 and max(mins[p] for p in clean180) == 989
    min_gt_all = sorted(p for p in primes if mins[p] > 180)
    assert min_gt_all == sorted(clean180 + SPECIAL) and len(min_gt_all) == 61
    max_min = max(mins.values())
    max_min_primes = sorted(p for p in primes if mins[p] == max_min)
    assert max_min == 989 and max_min_primes == [1979]
    assert S[1979] == [989, 1978]
    for p in SPECIAL:
        assert S[p] == PRED_S[p] and mins[p] == PRED_MIN[p]
        divs = [d for d in range(2, p) if (p - 1) % d == 0]
        assert [d for d in divs if d not in S[p]] == PRED_NONEXC[p]
    # special divisor cells
    entries = []
    total_special_cells = 0; special_c3 = 0; special_extra = 0; special_gcd = Counter()
    for p in SPECIAL:
        divs = [d for d in range(2, p) if (p - 1) % d == 0]
        for A in divs:
            assert E.ord_mod(p, A) == 1
            g = E.find_root(A, p, None)
            assert E.exact_order(g, A, None, p)
            mu = []; cur = [1]
            for _ in range(A):
                mu.append(cur); cur = E.pmulmod(cur, g, None, p)
            assert cur == [1] and len(set(tuple(x) for x in mu)) == A and mu[0] == [1]
            mu_t = [tuple(x) for x in mu]; one_t = (1,)
            for i in range(A - 1):
                assert tuple(E.pmulmod(mu[i], g, None, p)) == mu_t[i + 1], ("closure", A, p)
            assert tuple(E.pmulmod(mu[A - 1], g, None, p)) == one_t
            for i in range(A):
                assert tuple(E.pmulmod(mu[i], mu[(-i) % A], None, p)) == one_t, ("inverse", A, p)
            minus_one = (p - 1,)
            assert (minus_one in set(mu_t)) == (A % 2 == 0)
            c2 = 1 if A % 2 == 0 else 0
            if c2:
                assert mu[A // 2] == [p - 1] and E.fadd([1], mu[A // 2], p) == [0]
            c3 = sorted(E.close3_fast(mu, None, p))
            universal = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)} if A % 3 == 0 else set()
            if universal:
                assert universal.issubset(set(c3))
            extra = [pr for pr in c3 if pr not in universal]
            # split cell: deg gcd(Phi_A,f) = # primitive A-th roots g^u (u in U_A) with f(g^u)=0
            units = [k for k in range(1, A) if math.gcd(k, A) == 1]
            pows = [x[0] for x in mu]
            pairs = []; gds = []
            for (a, b) in extra:
                ab = (a + b) % A
                gd = 0
                for u in units:
                    if (pows[(u * ab) % A] + pows[(u * b) % A] + 1) % p == 0:
                        gd += 1
                gds.append(gd); special_gcd[gd] += 1; pairs.append([a, b, gd])
            eset = set(extra)
            assert set(((p * a) % A, (p * b) % A) for a, b in eset) == eset
            total_special_cells += 1; special_c3 += len(c3); special_extra += len(extra)
            entries.append({"p": p, "A": A, "d": 1, "g": [int(g[0])], "c2": c2, "is_exception": A in S[p],
                            "close2": c2, "c3": len(c3), "universal_pairs": [list(x) for x in sorted(universal)],
                            "extra_count": len(extra), "max_gcd_degree": (max(gds) if gds else None),
                            "gcd_hist": {str(k): Counter(gds)[k] for k in sorted(set(gds))}, "pairs": pairs})
    assert total_special_cells == 25 and len(entries) == 25
    # write tables
    minimal_table = {}
    for p in primes:
        divs = [d for d in range(2, p) if (p - 1) % d == 0]
        minimal_table[str(p)] = {"S": S[p], "min_split_order": mins[p],
                                 "non_exception_divisors": [d for d in divs if d not in set(S[p])]}
    atlas = {
        "schema": "ecdlp.t2244.atlas/1", "p_range": [201, 2000], "primes": primes,
        "divisor_checks_A_ge_2": divisor_checks, "divisor_checks_A_ge_3": div_ge3,
        "total_split_orders": total_split, "minimal_split_order_table": minimal_table,
        "prior_source": "verified S-02827/T-2237 rows_t2237.json global_exception_primes (199 A<=180 exception primes) read as data only",
        "summary": {"exception_primes_A180": 199, "exception_primes_A180_min_le_180": 196,
                    "special_above_180": SPECIAL, "exception_primes_A180_split_orders_total": 1148,
                    "clean_controls_A180": 58, "clean180_min_range": [181, 989],
                    "primes_min_gt_180": min_gt_all, "max_min_split_order": 989,
                    "max_min_primes": [1979], "S_1979": S[1979], "special_S": {str(p): S[p] for p in SPECIAL},
                    "special_min": {str(p): mins[p] for p in SPECIAL},
                    "special_non_exception_divisors": {str(p): PRED_NONEXC[p] for p in SPECIAL}},
    }
    with open(os.path.join(outdir, "atlas_t2244.json"), "w", encoding="utf-8") as fh:
        json.dump(atlas, fh, separators=(",", ":"), sort_keys=True)
    with open(os.path.join(outdir, "exceptions_t2244.json"), "w", encoding="utf-8") as fh:
        json.dump({"schema": "ecdlp.t2244.exceptions/1",
                   "note": "all 25 divisor cells (A>=2 dividing p-1) of p=1087,1181,1427 in F_p (d=1); g explicit primitive A-th root; close2=c2=1 iff 2|A; pairs [a,b,deg_gcd] for non-universal extra close3 pairs; universal pairs separated",
                   "entries": entries}, fh, separators=(",", ":"), sort_keys=True)
    result = {
        "ok": True, "p_range": [201, 2000], "primes": 257,
        "divisor_checks_A_ge_2": divisor_checks, "divisor_checks_A_ge_3": div_ge3,
        "split_exception_orders_total": total_split,
        "all_257_nonempty_S": True, "p_minus_1_exception_all_257": True,
        "exception_primes_A180": 199, "exc180_min_le_180": 196,
        "special_above_180": SPECIAL,
        "special_S": {str(p): S[p] for p in SPECIAL},
        "special_min": {str(p): mins[p] for p in SPECIAL},
        "special_non_exception_divisors": {str(p): PRED_NONEXC[p] for p in SPECIAL},
        "exc180_split_orders_total": 1148,
        "clean_controls_A180": 58, "clean180_min_range": [181, 989],
        "primes_min_gt_180_count": 61,
        "primes_min_gt_180_equals_clean_plus_special": True,
        "max_min_split_order": 989, "max_min_primes": [1979], "S_1979": S[1979],
        "special_cells_certified": 25, "special_c3_total": special_c3,
        "special_extra_total": special_extra,
        "special_gcd_hist": {str(k): special_gcd[k] for k in sorted(special_gcd)},
        "named_discrepancies": ["task text says 'every divisor A>=3 of p-1 (3,011 divisor cells)'; 3,011 is the count for A>=2 (2,754 cells have A>=3; A=2 contributes 257 cells), and A=2 is never exception so all S(p), split-order counts and listed non-exception divisor lists (which include 2) are unaffected"],
        "H_verdict": "supports",
        "no_peer_code_executed": True, "no_wallclock_claim": True, "no_sub_sqrt_claim": True,
    }
    assert len(json.dumps(result, separators=(",", ":"), sort_keys=True).encode()) < 6000, len(json.dumps(result, separators=(",", ":"), sort_keys=True).encode())
    with open(os.path.join(outdir, "results_t2244.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
    print("T-2244 producer: 257 primes, A>=2 checks %d (A>=3 %d), split orders %d, all nonempty/p-1; exc180=199 (196 min<=180, special %s), exc180 split orders %d, clean180=58 range 181..989, max min 989 at 1979; special 25 cells c3=%d extra=%d gcd %s; %.1fs"
          % (divisor_checks, div_ge3, total_split, SPECIAL, sum(len(S[p]) for p in exc180), special_c3, special_extra,
             dict(sorted(special_gcd.items())), time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
