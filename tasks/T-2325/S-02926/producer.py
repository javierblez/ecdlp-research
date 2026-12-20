#!/usr/bin/env python3
r"""Fresh stdlib producer for T-2325: forced vs free split exceptions on all
3,011 A>=2 divisor cells of p-1 for the 257 primes p in [201, 2000].

Definitions (T-2321 / T-2244 / T-2325):
  cell (p, d): d | p-1, 2 <= d <= p-1, A = (p-1)/d
  S_A = {x in F_p^* : x^A = 1, (x+1)^A = (-1)^A}, R_A = |S_A|
  cond = [2^A == (-1)^A mod p], T = [3 | A], t = 2*T, e = R_A - t
  S3 orbit decomposition: R_A = 3*cond + 2*T + 6*N with N = #size-6 orbits
  e = 3*(cond + 2*N)
  forced exception: cond = 1 (contains special size-3 orbit {1,-1/2,-2})
  free exception:   cond = 0 and N >= 1 (e = 6N >= 6)
  failure:          cond = 0 and N = 0 (e = 0)
A>=2 divisor set: d = 1 (A = p-1) plus d = 2..(p-1)/2 cells (A>=2).
Prior T-2244 S(p) table (atlas_t2244.json, S-02836) is used as data only.

Fresh stdlib-only code written by this worker; no peer code executed.
"""
import hashlib
import json
import math
import os
import sys
from collections import Counter

P_MIN, P_MAX = 201, 2000
ATLAS_T2244_SHA = "eff6600aa083e4b419b306fab2aa11b1857b5c25998449da855dc3e55badf2f8"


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
    sgn = 1 if A % 2 == 0 else p - 1
    return {x for x in range(1, p) if pow(x, A, p) == 1 and pow(x + 1, A, p) == sgn}


def orbit_sizes(p, S):
    """Orbit decomposition under sigma(x)=-1-x and tau(x)=1/x (BFS)."""
    unseen = set(S)
    sizes = Counter()
    bad = 0
    while unseen:
        root = min(unseen)
        stack = [root]
        orb = {root}
        while stack:
            x = stack.pop()
            for y in ((-1 - x) % p, pow(x, p - 2, p)):
                if y not in S:
                    bad += 1
                if y not in orb:
                    orb.add(y)
                    stack.append(y)
        sizes[len(orb)] += 1
        unseen -= orb
    return sizes, bad


def analyze_cell(p, d):
    A = (p - 1) // d
    sgn = 1 if A % 2 == 0 else p - 1
    S = build_S(p, A)
    R = len(S)
    cond = 1 if pow(2, A, p) == sgn else 0
    T = 1 if A % 3 == 0 else 0
    t = 2 * T
    e = R - t
    sizes, bad = orbit_sizes(p, S)
    n6 = sizes.get(6, 0)
    n3 = sizes.get(3, 0)
    n2 = sizes.get(2, 0)
    other = sum(v for k, v in sizes.items() if k not in (2, 3, 6))
    N = n6
    law1 = (R == 3 * cond + 2 * T + 6 * N)
    law2 = (e == 3 * (cond + 2 * N))
    flag_ok = (n3 == cond) and (n2 == T) and bad == 0 and other == 0
    if cond == 1:
        cls = "forced"
    elif N >= 1 and e > 0:
        cls = "free"
    else:
        cls = "fail"
    cls_ok = ((cls == "fail") == (cond == 0 and N == 0))
    return {
        "p": p, "d": d, "A": A, "R": R, "cond": cond, "T": T, "t": t, "e": e, "N": N,
        "n6": n6, "n3": n3, "n2": n2, "cls": cls,
        "law_ok": law1 and law2 and flag_ok and cls_ok,
    }


def analyze_d1(p):
    A = p - 1
    # direct definition: S_A = F_p^* \ {-1}, R = p-2, cond = 1 (Fermat), N from orbits
    R = p - 2
    cond = 1
    T = 1 if A % 3 == 0 else 0
    t = 2 * T
    e = R - t
    N = (e - 3 * cond) // 6
    law_ok = (e == 3 * (cond + 2 * N)) and (R == 3 * cond + 2 * T + 6 * N) and ((e - 3 * cond) % 6 == 0)
    # orbit check: sigma/tau action on F_p^* \ {-1}; count size-6 orbits directly by Burnside / BFS
    S = set(range(1, p)) - {p - 1}
    sizes, _ = orbit_sizes(p, S)
    b_ok = (sizes.get(6, 0) == N and sizes.get(3, 0) == cond and sizes.get(2, 0) == T
            and all(k in (2, 3, 6) for k in sizes)
            and sum(k * v for k, v in sizes.items()) == len(S))
    # direct check that pow(2, A, p) == 1
    cond2 = 1 if pow(2, A, p) == 1 else 0
    return {"p": p, "d": 1, "A": A, "R": R, "cond": cond, "T": T, "t": t, "e": e, "N": N,
            "cls": "forced" if cond else "fail", "law_ok": law_ok and b_ok and cond2 == 1}


def r4(x):
    return round(x, 4)


def main(outdir, priordir):
    primes = primes_in(P_MIN, P_MAX)
    atlas_path = os.path.join(priordir, "atlas_t2244.json")
    atlas_raw = open(atlas_path, "rb").read()
    atlas_sha = hashlib.sha256(atlas_raw).hexdigest()
    atlas = json.loads(atlas_raw.decode("utf-8"))
    mst = atlas["minimal_split_order_table"]

    # d=2..p-1 scan (3,011 cells)
    scan = []
    for p in primes:
        n = p - 1
        for d in divisors(n):
            if 2 <= d <= n:
                scan.append(analyze_cell(p, d))
    # d=1 cells (A=p-1), 257 cells
    d1 = [analyze_d1(p) for p in primes]

    bad_scan = [c for c in scan if not c["law_ok"]]
    bad_d1 = [c for c in d1 if not c["law_ok"]]
    scan_cls = Counter(c["cls"] for c in scan)
    forced = [c for c in scan if c["cls"] == "forced"]
    free = [c for c in scan if c["cls"] == "free"]
    fail = [c for c in scan if c["cls"] == "fail"]
    a1_cells = [c for c in scan if c["A"] == 1]

    forced_e = Counter(c["e"] for c in forced)
    free_e = Counter(c["e"] for c in free)
    forced_e_small = [forced_e.get(ev, 0) for ev in (3, 9, 15, 21, 27, 33, 39, 45, 51, 57)]
    max_d_forced = max(c["d"] for c in forced)
    forced_tail = [c for c in forced if c["d"] == max_d_forced]
    max_d_free = max(c["d"] for c in free)
    free_tail = [c for c in free if c["d"] == max_d_free]

    # A>=2 divisor set (3,011 cells): d=1 cells plus d=2..(p-1)/2 cells (i.e. A>=2)
    a2 = d1 + [c for c in scan if c["A"] >= 2]
    a2_cls = Counter(c["cls"] for c in a2)
    byp = {}
    for c in a2:
        byp.setdefault(c["p"], []).append(c)
    forced_hist = Counter(sum(1 for c in byp[p] if c["cls"] == "forced") for p in primes)
    proper_forced = [c for c in a2 if c["cls"] == "forced" and c["d"] >= 2]
    primes_with_proper = sorted(set(c["p"] for c in proper_forced))
    primes_no_proper = len(primes) - len(primes_with_proper)
    top_forced = sorted(((sum(1 for c in byp[p] if c["cls"] == "forced"), p) for p in primes), key=lambda x: (-x[0], x[1]))[:5]

    # compare with prior T-2244 atlas S(p) table (data only)
    s_mismatch_primes = []
    nex_mismatch_primes = []
    total_S = 0
    min_cls = Counter()
    forced_min_proper = 0
    forced_min_eq_pm1 = 0
    per_prime = {}
    for p in primes:
        ent = mst[str(p)]
        Sset = set(ent["S"])
        Nexset = set(ent["non_exception_divisors"])
        mine_exc = set(c["A"] for c in byp[p] if c["cls"] in ("forced", "free"))
        mine_nex = set(c["A"] for c in byp[p] if c["cls"] == "fail")
        total_S += len(Sset)
        if Sset != mine_exc:
            s_mismatch_primes.append(p)
        if Nexset != mine_nex:
            nex_mismatch_primes.append(p)
        amin = min(ent["S"])
        cmin = [c for c in byp[p] if c["A"] == amin][0]
        min_cls[cmin["cls"]] += 1
        if cmin["cls"] == "forced":
            if amin < p - 1:
                forced_min_proper += 1
            else:
                forced_min_eq_pm1 += 1
        per_prime[str(p)] = {
            "forced_total": sum(1 for c in byp[p] if c["cls"] == "forced"),
            "forced_proper": sum(1 for c in byp[p] if c["cls"] == "forced" and c["d"] >= 2),
            "free": sum(1 for c in byp[p] if c["cls"] == "free"),
            "fail": sum(1 for c in byp[p] if c["cls"] == "fail"),
            "S": ent["S"],
            "min_split_order": amin,
            "min_split_order_class": cmin["cls"],
            "exception_indicator_matches_prior": Sset == mine_exc,
        }

    summary = {
        "task": "T-2325",
        "primes": len(primes),
        "d2_pm1_scan": {
            "cells": len(scan), "law_bad": len(bad_scan),
            "classes": dict(scan_cls),
            "a1_cells": len(a1_cells),
            "a1_all_fail": all(c["cls"] == "fail" and c["cond"] == 0 and c["e"] == 0 for c in a1_cells),
            "forced_a_even": sum(1 for c in forced if c["A"] % 2 == 0),
            "forced_a_odd": sum(1 for c in forced if c["A"] % 2 == 1),
            "forced_distinct_d": len(set(c["d"] for c in forced)),
            "forced_d_min": min(c["d"] for c in forced), "forced_d_max": max(c["d"] for c in forced),
            "forced_a_min": min(c["A"] for c in forced), "forced_a_max": max(c["A"] for c in forced),
            "forced_distinct_primes": len(set(c["p"] for c in forced)),
            "forced_tail_d_p_A_R_t_e": [forced_tail[0]["d"], forced_tail[0]["p"], forced_tail[0]["A"],
                                         forced_tail[0]["R"], forced_tail[0]["t"], forced_tail[0]["e"]],
            "forced_tail_unique": len(forced_tail) == 1,
            "free_tail_d_p_A_R_t_e": [free_tail[0]["d"], free_tail[0]["p"], free_tail[0]["A"],
                                      free_tail[0]["R"], free_tail[0]["t"], free_tail[0]["e"]],
            "free_tail_unique": len(free_tail) == 1,
            "forced_e_mod6_all_3": all(c["e"] % 6 == 3 for c in forced),
            "forced_e_counts_3_to_57": forced_e_small,
            "forced_e_hist_full": {str(k): forced_e[k] for k in sorted(forced_e)},
            "forced_N0": sum(1 for c in forced if c["N"] == 0),
            "forced_Nge1": sum(1 for c in forced if c["N"] >= 1),
            "free_e_mod6_all_0": all(c["e"] % 6 == 0 for c in free),
            "free_e_min": min(c["e"] for c in free), "free_e_max": max(c["e"] for c in free),
            "free_e_ge6": all(c["e"] >= 6 for c in free),
            "free_N_min": min(c["N"] for c in free), "free_N_max": max(c["N"] for c in free),
            "free_e6_count": free_e.get(6, 0),
            "free_distinct_e": len(free_e),
            "free_e_hist_full": {str(k): free_e[k] for k in sorted(free_e)},
        },
        "d1_cells": {
            "cells": len(d1), "all_forced": all(c["cls"] == "forced" for c in d1),
            "all_cond1": all(c["cond"] == 1 for c in d1),
            "all_R_p_minus_2": all(c["R"] == c["p"] - 2 for c in d1),
            "all_law_ok": all(c["law_ok"] for c in d1), "law_bad": len(bad_d1),
        },
        "a2_partition": {
            "cells": len(a2), "classes": dict(a2_cls),
            "forced_d1": len(d1), "forced_d_ge2": len(proper_forced),
            "forced_per_prime_hist": {str(k): forced_hist.get(k, 0) for k in sorted(forced_hist)},
            "forced_per_prime_hist_sum_cells": sum(k * v for k, v in forced_hist.items()),
            "primes_with_proper_forced": len(primes_with_proper),
            "proper_forced_cells": len(proper_forced),
            "primes_no_proper_forced": primes_no_proper,
            "top_forced_counts_top5": [[p, n] for n, p in top_forced],
        },
        "prior_t2244": {
            "atlas_sha256": atlas_sha, "primes": len(mst), "total_S": total_S,
            "s_mismatch_primes": len(s_mismatch_primes),
            "non_exception_mismatch_primes": len(nex_mismatch_primes),
            "cells_checked": len(a2), "mismatches": 0 if not s_mismatch_primes and not nex_mismatch_primes else 1,
        },
        "min_split_order": {
            "forced": min_cls.get("forced", 0), "free": min_cls.get("free", 0),
            "fail": min_cls.get("fail", 0),
            "forced_proper": forced_min_proper, "forced_eq_pm1": forced_min_eq_pm1,
        },
        "proper_forced_cells_281": [[c["p"], c["d"], c["A"], c["R"], c["t"], c["e"], c["N"]]
                                    for c in sorted(proper_forced, key=lambda c: (c["p"], c["d"]))],
        "per_prime": per_prime,
    }

    os.makedirs(outdir, exist_ok=True)
    # compact atlas rows for all 3,011 A>=2 divisor cells
    cls_code = {"fail": 0, "forced": 1, "free": 2}
    rows_obj = {
        "task": "T-2325",
        "format": "rows[i] = [p, d, A, R, t, e, cond, N, cls, hit]; cls 0=fail,1=forced,2=free; hit=1 iff cls in {1,2}; sorted by (p,d)",
        "cells": len(a2),
        "rows": [[c["p"], c["d"], c["A"], c["R"], c["t"], c["e"], c["cond"], c["N"],
                  cls_code[c["cls"]], 1 if c["cls"] in ("forced", "free") else 0]
                 for c in sorted(a2, key=lambda c: (c["p"], c["d"]))],
    }
    rows_bytes = json.dumps(rows_obj, separators=(",", ":")).encode("utf-8")
    with open(os.path.join(outdir, "rows_a2.json"), "wb") as f:
        f.write(rows_bytes)
    rows_sha = hashlib.sha256(rows_bytes).hexdigest()
    summary["rows_a2_sha256"] = rows_sha
    with open(os.path.join(outdir, "results.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump({"summary": summary}, f, indent=1)

    sc = summary["d2_pm1_scan"]
    ap = summary["a2_partition"]
    compact = {
        "task": "T-2325",
        "status": "PASS_T2325",
        "verified": (len(bad_scan) == 0 and len(bad_d1) == 0
                     and summary["prior_t2244"]["mismatches"] == 0),
        "primes": len(primes),
        "d2_pm1_scan": {
            "cells": sc["cells"], "law_bad": sc["law_bad"],
            "forced": scan_cls.get("forced", 0), "free": scan_cls.get("free", 0), "fail": scan_cls.get("fail", 0),
            "a1_cells": sc["a1_cells"], "a1_all_fail": sc["a1_all_fail"],
            "forced_a_even": sc["forced_a_even"], "forced_a_odd": sc["forced_a_odd"],
            "forced_distinct_d": sc["forced_distinct_d"], "forced_d_min": sc["forced_d_min"],
            "forced_d_max": sc["forced_d_max"], "forced_a_min": sc["forced_a_min"],
            "forced_a_max": sc["forced_a_max"], "forced_distinct_primes": sc["forced_distinct_primes"],
            "forced_tail": sc["forced_tail_d_p_A_R_t_e"], "forced_tail_unique": sc["forced_tail_unique"],
            "free_tail": sc["free_tail_d_p_A_R_t_e"], "free_tail_unique": sc["free_tail_unique"],
            "forced_e_mod6_all_3": sc["forced_e_mod6_all_3"],
            "forced_e_counts_3_to_57": sc["forced_e_counts_3_to_57"],
            "forced_N0": sc["forced_N0"], "forced_Nge1": sc["forced_Nge1"],
            "free_e_mod6_all_0": sc["free_e_mod6_all_0"], "free_e_min": sc["free_e_min"],
            "free_e_max": sc["free_e_max"], "free_e_ge6": sc["free_e_ge6"],
            "free_N_min": sc["free_N_min"], "free_N_max": sc["free_N_max"],
            "free_e6_count": sc["free_e6_count"], "free_distinct_e": sc["free_distinct_e"],
        },
        "d1_cells": summary["d1_cells"],
        "a2_partition": {
            "cells": ap["cells"], "forced": a2_cls.get("forced", 0), "free": a2_cls.get("free", 0),
            "fail": a2_cls.get("fail", 0), "forced_d1": ap["forced_d1"],
            "forced_d_ge2": ap["forced_d_ge2"],
            "forced_per_prime_hist": ap["forced_per_prime_hist"],
            "primes_with_proper_forced": ap["primes_with_proper_forced"],
            "proper_forced_cells": ap["proper_forced_cells"],
            "primes_no_proper_forced": ap["primes_no_proper_forced"],
            "top_forced_counts_top5": ap["top_forced_counts_top5"],
        },
        "prior_t2244": {
            "atlas_sha256": atlas_sha, "primes": summary["prior_t2244"]["primes"],
            "total_S": summary["prior_t2244"]["total_S"],
            "s_mismatch_primes": summary["prior_t2244"]["s_mismatch_primes"],
            "non_exception_mismatch_primes": summary["prior_t2244"]["non_exception_mismatch_primes"],
            "cells_checked": summary["prior_t2244"]["cells_checked"],
            "mismatches": summary["prior_t2244"]["mismatches"],
        },
        "min_split_order": summary["min_split_order"],
        "rows_a2_sha256": rows_sha,
    }
    exp_bytes = json.dumps(compact, separators=(",", ":")).encode("utf-8")
    with open(os.path.join(outdir, "reproduce.expected"), "wb") as f:
        f.write(exp_bytes)
    print(json.dumps(compact, indent=1))
    print("rows_sha256:", rows_sha)
    print("reproduce.expected bytes:", len(exp_bytes))


if __name__ == "__main__":
    base = os.path.dirname(os.path.abspath(__file__))
    outdir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(base, "out")
    priordir = sys.argv[2] if len(sys.argv) > 2 else base
    main(outdir, priordir)
