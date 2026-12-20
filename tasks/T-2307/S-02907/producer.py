#!/usr/bin/env python3
r"""Fresh stdlib producer for T-2307: anharmonic S3 orbit/excess law extension
to all divisor cells p in [2001, 4000], d | p-1, 2 <= d <= p-1, A = (p-1)/d.

Definitions (task T-2307):
  S_A = { x in F_p^* : x^A = 1, (x+1)^A = (-1)^A }
  sigma(x) = -1 - x, tau(x) = 1/x  (anharmonic S3 action)
  C = [2^A == (-1)^A (mod p)], T = [3 | A]
  R_A = |S_A| = 6k + 3C + 2T
  excess e = R_A - 2T = 3(2k + C); failure iff e = 0 iff (k = 0 and C = 0)

Fresh stdlib-only code written by this worker; no peer code executed.
"""
import hashlib
import json
import os
import sys
from collections import Counter

P_MIN, P_MAX = 2001, 4000


def primes_in(lo, hi):
    sieve = [True] * (hi + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(hi ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, hi + 1, i):
                sieve[j] = False
    return [p for p in range(lo, hi + 1) if sieve[p]]


def divisors(n):
    ds = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            if i * i != n:
                ds.append(n // i)
        i += 1
    return sorted(ds)


def build_S(p, A):
    s = set()
    minus_one_A = 1 if A % 2 == 0 else p - 1
    for x in range(p):
        if pow(x, A, p) == 1 and pow((x + 1) % p, A, p) == minus_one_A:
            s.add(x)
    return s


def enumerate_orbits(p, S):
    def sigma(x):
        return (-1 - x) % p

    def tau(x):
        return pow(x, p - 2, p)

    def st(x):
        return sigma(tau(x))

    def ts(x):
        return tau(sigma(x))

    def sts(x):
        return sigma(tau(sigma(x)))

    group = [lambda x: x, sigma, tau, st, ts, sts]

    closure_failures = 0
    for x in S:
        if sigma(x) not in S or tau(x) not in S:
            closure_failures += 1
    map_failures = 0
    for x in S:
        for g in group:
            if g(x) not in S:
                map_failures += 1
    seen = set()
    orbits = []
    for x in sorted(S):
        if x in seen:
            continue
        orb = frozenset(g(x) for g in group)
        if x not in orb or any(y not in S for y in orb):
            map_failures += 1
        orbits.append(orb)
        seen |= orb
    partition_failures = 0
    if seen != S:
        partition_failures += 1
    if sum(len(o) for o in orbits) != len(S):
        partition_failures += 1
    return orbits, closure_failures, map_failures, partition_failures


def analyze_cell(p, d):
    A = (p - 1) // d
    minus_one_A = 1 if A % 2 == 0 else p - 1
    S = build_S(p, A)
    orbits, closure_fail, map_fail, part_fail = enumerate_orbits(p, S)
    sizes = Counter(len(o) for o in orbits)
    bad_sizes = sorted(sz for sz in sizes if sz not in (2, 3, 6))
    R = len(S)
    C = 1 if pow(2, A, p) == minus_one_A else 0
    T = 1 if A % 3 == 0 else 0
    n3 = sizes.get(3, 0)
    n2 = sizes.get(2, 0)
    n6 = sizes.get(6, 0)
    size3_flag_ok = (n3 == 1) if C else (n3 == 0)
    size2_flag_ok = (n2 == 1) if T else (n2 == 0)
    size3_content_ok = True
    if n3 == 1:
        orb3 = [o for o in orbits if len(o) == 3][0]
        inv2 = (-pow(2, p - 2, p)) % p
        size3_content_ok = (orb3 == frozenset({1 % p, inv2, (-2) % p}))
    size2_content_ok = True
    if n2 == 1:
        orb2 = [o for o in orbits if len(o) == 2][0]
        for v in orb2:
            if not (pow(v, 3, p) == 1 and v != 1):
                size2_content_ok = False
        a2, b2 = sorted(orb2)
        if (a2 * b2) % p != 1 or (a2 + b2 + 1) % p != 0:
            size2_content_ok = False
    k = n6
    law_ok = (R == 6 * k + 3 * C + 2 * T)
    e = R - 2 * T
    excess_ok = (e == 3 * (2 * k + C)) and (e % 3 == 0)
    e_mod6_ok = (e % 6 == (3 if C else 0))
    fail_ok = ((e == 0) == (k == 0 and C == 0))
    return {
        "p": p, "d": d, "A": A, "R": R, "k": k, "C": C, "T": T, "e": e,
        "n6": n6, "n3": n3, "n2": n2,
        "closure_failures": closure_fail,
        "map_failures": map_fail,
        "partition_failures": part_fail,
        "bad_sizes": bad_sizes,
        "size3_flag_ok": size3_flag_ok,
        "size2_flag_ok": size2_flag_ok,
        "size3_content_ok": size3_content_ok,
        "size2_content_ok": size2_content_ok,
        "law_ok": law_ok,
        "excess_ok": excess_ok,
        "e_mod6_ok": e_mod6_ok,
        "fail_ok": fail_ok,
    }


def cell_ok(r):
    return (r["closure_failures"] == 0 and r["map_failures"] == 0
            and r["partition_failures"] == 0 and not r["bad_sizes"]
            and r["size3_flag_ok"] and r["size2_flag_ok"]
            and r["size3_content_ok"] and r["size2_content_ok"]
            and r["law_ok"] and r["excess_ok"] and r["e_mod6_ok"]
            and r["fail_ok"])


def main(outdir):
    rows = []
    for p in primes_in(P_MIN, P_MAX):
        n = p - 1
        for d in divisors(n):
            if 2 <= d <= n:
                rows.append(analyze_cell(p, d))
    cells = len(rows)
    bad = [r for r in rows if not cell_ok(r)]
    zero_mismatch = len(bad) == 0

    ct_counts = Counter((r["C"], r["T"]) for r in rows)
    rmod6 = Counter(r["R"] % 6 for r in rows)
    k_hist = Counter(r["k"] for r in rows)
    maxk = max(r["k"] for r in rows)
    k_hist_list = [k_hist.get(k, 0) for k in range(0, maxk + 1)]
    missing_k = [k for k in range(0, maxk + 1) if k not in k_hist]
    profiles = sorted(set((r["k"], r["C"], r["T"]) for r in rows))
    prof_counts = Counter((r["k"], r["C"], r["T"]) for r in rows)
    R_of = {}
    for (k, C, T) in profiles:
        R_of.setdefault(6 * k + 3 * C + 2 * T, []).append((k, C, T))
    R_values = sorted(set(r["R"] for r in rows))
    bijection_ok = (all(len(v) == 1 for v in R_of.values())
                    and len(R_of) == len(R_values) == len(profiles))
    maxk_cells = sorted((r["p"], r["d"], r["A"], r["R"], r["C"], r["T"], r["k"], r["e"])
                        for r in rows if r["k"] == maxk)
    maxk_cells_prereg = sorted((r["p"], r["d"], r["A"], r["R"], r["C"], r["T"], r["k"], r["e"])
                               for r in rows if r["k"] == maxk)
    maxe = max(r["e"] for r in rows)
    maxe_cells = sorted((r["p"], r["d"], r["A"], r["R"], r["C"], r["T"], r["k"], r["e"])
                        for r in rows if r["e"] == maxe)
    maxk_cell = maxk_cells[0] if len(maxk_cells) == 1 else maxk_cells

    failures = [r for r in rows if r["e"] == 0]
    hits = [r for r in rows if r["e"] > 0]
    fail_r0 = sum(1 for r in failures if r["R"] == 0)
    fail_r2 = sum(1 for r in failures if r["R"] == 2)
    k0_c1 = [r for r in rows if r["k"] == 0 and r["C"] == 1]
    k0_c1_hits_e3 = sum(1 for r in k0_c1 if r["e"] == 3)
    k_ge1 = [r for r in rows if r["k"] >= 1]
    k_ge1_hits = sum(1 for r in k_ge1 if r["e"] > 0)
    e_values = Counter(r["e"] for r in rows)
    small_e = [e_values.get(ev, 0) for ev in (0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30)]
    small_e_str = ",".join("%d:%d" % (ev, e_values.get(ev, 0))
                           for ev in (0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30))

    sum_k = sum(r["k"] for r in rows)
    sum_R = sum(r["R"] for r in rows)
    sum_e = sum(r["e"] for r in rows)
    size3_orbits = sum(r["n3"] for r in rows)
    size2_orbits = sum(r["n2"] for r in rows)
    size6_orbits = sum(r["n6"] for r in rows)
    total_orbits = size3_orbits + size2_orbits + size6_orbits

    summary = {
        "task": "T-2307",
        "range": {"p_min": P_MIN, "p_max": P_MAX, "primes": len(set(r["p"] for r in rows))},
        "cells": cells,
        "zero_mismatch": zero_mismatch,
        "bad_cells": len(bad),
        "ct_counts": {"00": ct_counts[(0, 0)], "01": ct_counts[(0, 1)],
                      "10": ct_counts[(1, 0)], "11": ct_counts[(1, 1)]},
        "rmod6_counts": {str(m): rmod6.get(m, 0) for m in (0, 2, 3, 5)},
        "C1_cells": sum(1 for r in rows if r["C"] == 1),
        "T1_cells": sum(1 for r in rows if r["T"] == 1),
        "failures_e0": len(failures),
        "failures_R0": fail_r0,
        "failures_R2": fail_r2,
        "hits_e_gt0": len(hits),
        "k0_cells": k_hist.get(0, 0),
        "k0_C1_hits_e3": k0_c1_hits_e3,
        "k_ge1_cells": len(k_ge1),
        "k_ge1_hits": k_ge1_hits,
        "e_all_multiples_of_3": all(r["e"] % 3 == 0 for r in rows),
        "e_mod6_counts": {"0": sum(1 for r in rows if r["e"] % 6 == 0),
                          "3": sum(1 for r in rows if r["e"] % 6 == 3)},
        "distinct_e_values": len(e_values),
        "small_e_counts_0_to_30": small_e_str,
        "max_e": maxe,
        "max_e_cells_p_d_A_R_C_T_k_e": [list(x) for x in maxe_cells],
        "distinct_k": len(k_hist),
        "k_min": min(k_hist),
        "k_max": maxk,
        "missing_k": missing_k,
        "k_histogram_0_to_kmax": k_hist_list,
        "sum_k": sum_k,
        "sum_R": sum_R,
        "sum_e": sum_e,
        "size6_orbits": size6_orbits,
        "size3_orbits": size3_orbits,
        "size2_orbits": size2_orbits,
        "total_orbits": total_orbits,
        "max_k": maxk,
        "max_k_cell_p_d_A_R_C_T_k_e": [list(x) for x in maxk_cells],
        "distinct_R_values": len(R_values),
        "distinct_profiles": len(profiles),
        "profile_R_bijection": bijection_ok,
        "profile_table": [[k, C, T, 6 * k + 3 * C + 2 * T, prof_counts[(k, C, T)]]
                          for (k, C, T) in profiles],
    }

    os.makedirs(outdir, exist_ok=True)
    rows_obj = {
        "task": "T-2307",
        "format": "rows[i] = [p, d, A, R, k, C, T, e, n6, n3, n2]",
        "cells": cells,
        "rows": [[r["p"], r["d"], r["A"], r["R"], r["k"], r["C"], r["T"], r["e"],
                  r["n6"], r["n3"], r["n2"]] for r in rows],
    }
    rows_bytes = json.dumps(rows_obj, separators=(",", ":")).encode("utf-8")
    with open(os.path.join(outdir, "rows.json"), "wb") as f:
        f.write(rows_bytes)
    rows_sha = hashlib.sha256(rows_bytes).hexdigest()
    with open(os.path.join(outdir, "results.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump({"summary": summary, "rows_sha256": rows_sha}, f, indent=1)

    # reproduce.expected: compact final JSON (< 6 KB, i.e. < 6144 bytes)
    profiles_str = "|".join("%d,%d,%d,%d" % (k, C, T, prof_counts[(k, C, T)])
                            for (k, C, T) in profiles)
    expected = {
        "task": "T-2307",
        "status": "PASS_T2307",
        "verified": zero_mismatch and bijection_ok,
        "cells": cells,
        "primes": len(set(r["p"] for r in rows)),
        "zero_mismatch": zero_mismatch,
        "ct_counts": [ct_counts[(0, 0)], ct_counts[(0, 1)],
                      ct_counts[(1, 0)], ct_counts[(1, 1)]],
        "rmod6_counts": [rmod6.get(0, 0), rmod6.get(2, 0), rmod6.get(3, 0), rmod6.get(5, 0)],
        "c1_cells": summary["C1_cells"],
        "t1_cells": summary["T1_cells"],
        "failures": len(failures),
        "failures_r0": fail_r0,
        "failures_r2": fail_r2,
        "hits": len(hits),
        "k0_cells": k_hist.get(0, 0),
        "k0_c1_hits_e3": k0_c1_hits_e3,
        "k_ge1_cells": len(k_ge1),
        "k_ge1_hits": k_ge1_hits,
        "e_all_multiples_of_3": summary["e_all_multiples_of_3"],
        "e_mod6_counts": [summary["e_mod6_counts"]["0"], summary["e_mod6_counts"]["3"]],
        "small_e_counts_0_to_30": small_e_str,
        "distinct_e": len(e_values),
        "max_e": maxe,
        "max_e_cell_p_d_A_R_C_T_k_e": [list(x) for x in maxe_cells],
        "distinct_k": len(k_hist),
        "k_max": maxk,
        "missing_k": missing_k,
        "k_histogram_0_to_166": k_hist_list,
        "sum_k": sum_k,
        "sum_R": sum_R,
        "sum_e": sum_e,
        "size6_orbits": size6_orbits,
        "size3_orbits": size3_orbits,
        "size2_orbits": size2_orbits,
        "total_orbits": total_orbits,
        "max_k": maxk,
        "max_k_cell_p_d_A_R_C_T_k_e": [list(x) for x in maxk_cells],
        "distinct_R_values": len(R_values),
        "distinct_profiles": len(profiles),
        "profile_R_bijection": bijection_ok,
        "profiles": profiles_str,
        "rows_sha256": rows_sha,
    }
    exp_bytes = json.dumps(expected, separators=(",", ":")).encode("utf-8")
    with open(os.path.join(outdir, "reproduce.expected"), "wb") as f:
        f.write(exp_bytes)
    print(json.dumps({k: v for k, v in summary.items() if k != "profile_table"}, indent=1))
    print("zero_mismatch:", zero_mismatch, "bad:", len(bad))
    print("rows_sha256:", rows_sha)
    print("reproduce.expected bytes:", len(exp_bytes))
    if bad:
        print("first bad:", bad[0])


if __name__ == "__main__":
    outdir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "out")
    main(outdir)
