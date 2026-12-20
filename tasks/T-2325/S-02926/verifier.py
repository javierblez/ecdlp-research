#!/usr/bin/env python3
r"""Fresh stdlib verifier for T-2325 (independent implementation).

Recomputes from scratch, without importing producer.py:
  * all 257 primes p in [201, 2000], divisors d | p-1, 2 <= d <= p-1 (3,011 cells)
    with A=(p-1)/d, S_A={x in F_p^*: x^A=1,(x+1)^A=(-1)^A}, R_A=|S_A|,
    cond=[2^A=(-1)^A mod p], T=[3|A], t=2T, e=R_A-t, N from the S3 orbit
    decomposition (BFS under sigma(x)=-1-x and tau(x)=1/x)
  * forced/free/failure classification: cond=1 forced; cond=0,N>=1 free;
    cond=0,N=0 failure (e=0); identity R_A = 3*cond + 2T + 6N, e = 3(cond+2N)
  * d=1 cells (A=p-1): R=p-2, cond=1, law and orbit check
  * A>=2 divisor partition (d=1 plus A>=2 cells): 538/784/1689
  * per-prime forced histogram, proper forced cells, top primes, minimal split
    order classification
  * per-cell exception indicator vs the prior T-2244 atlas S(p) table (data only;
    SHA-256 checked)
  * rows_a2.json equals the recomputed atlas and its SHA-256 matches
  * compact JSON equals reproduce.expected (size < 6 KB)
Prints compact JSON on stdout; PASS/FAIL to stderr; exit 0 on PASS.
"""
import hashlib
import json
import math
import os
import sys
import time
from collections import Counter, deque

P_LO, P_HI = 201, 2000
ATLAS_SHA = "eff6600aa083e4b419b306fab2aa11b1857b5c25998449da855dc3e55badf2f8"
MAX_EXPECTED = 6144


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def divs(n):
    out = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
        d += 1
    return sorted(out)


def orbit_decompose(p, S):
    seen = set()
    counts = Counter()
    escaped = 0
    for root in sorted(S):
        if root in seen:
            continue
        q = deque([root])
        orb = {root}
        while q:
            x = q.popleft()
            for y in ((-1 - x) % p, pow(x, p - 2, p)):
                if y not in S:
                    escaped += 1
                elif y not in orb:
                    orb.add(y)
                    q.append(y)
        seen |= orb
        counts[len(orb)] += 1
    return counts, escaped


def cell(p, d):
    A = (p - 1) // d
    m1 = p - 1
    sgn = 1 if A % 2 == 0 else m1
    S = set()
    for x in range(1, p):
        if pow(x, A, p) == 1 and pow(x + 1, A, p) == sgn:
            S.add(x)
    R = len(S)
    cond = 1 if pow(2, A, p) == sgn else 0
    T = 1 if A % 3 == 0 else 0
    t = 2 * T
    e = R - t
    counts, escaped = orbit_decompose(p, S)
    N = counts.get(6, 0)
    ok = (escaped == 0 and all(k in (2, 3, 6) for k in counts)
          and counts.get(3, 0) == cond and counts.get(2, 0) == T
          and sum(k * v for k, v in counts.items()) == R
          and R == 3 * cond + 2 * T + 6 * N and e == 3 * (cond + 2 * N)
          and (e == 0) == (cond == 0 and N == 0)
          and ((cond == 1) or (cond == 0 and (N >= 1) == (e > 0))))
    cls = "forced" if cond == 1 else ("free" if N >= 1 else "fail")
    return {"p": p, "d": d, "A": A, "R": R, "cond": cond, "T": T, "t": t, "e": e, "N": N,
            "cls": cls, "ok": ok}


def d1_cell(p):
    A = p - 1
    R = p - 2
    T = 1 if A % 3 == 0 else 0
    t = 2 * T
    e = R - t
    N = (e - 3) // 6 if (e - 3) % 6 == 0 and e >= 3 else -1
    S = set(range(1, p)) - {p - 1}
    counts, escaped = orbit_decompose(p, S)
    ok = (pow(2, A, p) == 1 and escaped == 0
          and all(k in (2, 3, 6) for k in counts)
          and counts.get(6, 0) == N and counts.get(3, 0) == 1 and counts.get(2, 0) == T
          and sum(k * v for k, v in counts.items()) == R
          and R == 3 + 2 * T + 6 * N and e == 3 * (1 + 2 * N))
    return {"p": p, "d": 1, "A": A, "R": R, "cond": 1, "T": T, "t": t, "e": e, "N": N,
            "cls": "forced", "ok": ok}


def main(base):
    t0 = time.time()
    fails = []
    atlas_raw = open(os.path.join(base, "atlas_t2244.json"), "rb").read()
    atlas_sha = hashlib.sha256(atlas_raw).hexdigest()
    if atlas_sha != ATLAS_SHA:
        fails.append("prior atlas SHA mismatch")
    atlas = json.loads(atlas_raw.decode("utf-8"))
    mst = atlas["minimal_split_order_table"]
    primes = [p for p in range(P_LO, P_HI + 1) if is_prime(p)]
    if len(primes) != 257:
        fails.append("prime count %d != 257" % len(primes))

    scan = []
    for p in primes:
        n = p - 1
        for d in divs(n):
            if 2 <= d <= n:
                scan.append(cell(p, d))
    d1 = [d1_cell(p) for p in primes]
    if any(not c["ok"] for c in scan):
        fails.append("cell law failure in scan")
    if any(not c["ok"] for c in d1):
        fails.append("d=1 cell law failure")

    sc_cls = Counter(c["cls"] for c in scan)
    forced = [c for c in scan if c["cls"] == "forced"]
    free = [c for c in scan if c["cls"] == "free"]
    a1 = [c for c in scan if c["A"] == 1]
    forced_e = Counter(c["e"] for c in forced)
    free_e = Counter(c["e"] for c in free)
    max_d_f = max(c["d"] for c in forced)
    tail_f = [c for c in forced if c["d"] == max_d_f]
    max_d_r = max(c["d"] for c in free)
    tail_r = [c for c in free if c["d"] == max_d_r]

    a2 = d1 + [c for c in scan if c["A"] >= 2]
    a2_cls = Counter(c["cls"] for c in a2)
    byp = {}
    for c in a2:
        byp.setdefault(c["p"], []).append(c)
    fhist = Counter(sum(1 for c in byp[p] if c["cls"] == "forced") for p in primes)
    proper = [c for c in a2 if c["cls"] == "forced" and c["d"] >= 2]
    primes_proper = sorted(set(c["p"] for c in proper))
    top5 = sorted(((sum(1 for c in byp[p] if c["cls"] == "forced"), p) for p in primes), key=lambda z: (-z[0], z[1]))[:5]

    s_mis = 0
    n_mis = 0
    total_S = 0
    mcls = Counter()
    fmin_proper = 0
    fmin_pm1 = 0
    for p in primes:
        ent = mst[str(p)]
        sset = set(ent["S"])
        nset = set(ent["non_exception_divisors"])
        mine_exc = set(c["A"] for c in byp[p] if c["cls"] != "fail")
        mine_fail = set(c["A"] for c in byp[p] if c["cls"] == "fail")
        total_S += len(sset)
        if sset != mine_exc:
            s_mis += 1
        if nset != mine_fail:
            n_mis += 1
        amin = min(ent["S"])
        cmin = [c for c in byp[p] if c["A"] == amin][0]
        mcls[cmin["cls"]] += 1
        if cmin["cls"] == "forced":
            if amin < p - 1:
                fmin_proper += 1
            else:
                fmin_pm1 += 1

    # rows_a2.json checks
    rows_raw = open(os.path.join(base, "rows_a2.json"), "rb").read()
    rows_obj = json.loads(rows_raw.decode("utf-8"))
    rows_sha = hashlib.sha256(rows_raw).hexdigest()
    code = {"fail": 0, "forced": 1, "free": 2}
    rec_rows = [[c["p"], c["d"], c["A"], c["R"], c["t"], c["e"], c["cond"], c["N"],
                 code[c["cls"]], 0 if c["cls"] == "fail" else 1]
                for c in sorted(a2, key=lambda c: (c["p"], c["d"]))]
    if rows_obj.get("rows") != rec_rows:
        fails.append("rows_a2.json does not match recomputed atlas")

    exp_raw = open(os.path.join(base, "reproduce.expected"), "rb").read()
    expected = json.loads(exp_raw.decode("utf-8"))
    if len(exp_raw) >= MAX_EXPECTED:
        fails.append("reproduce.expected is %d bytes" % len(exp_raw))

    got = {
        "task": "T-2325",
        "status": "PASS_T2325",
        "verified": (all(c["ok"] for c in scan) and all(c["ok"] for c in d1) and s_mis == 0 and n_mis == 0),
        "primes": len(primes),
        "d2_pm1_scan": {
            "cells": len(scan), "law_bad": sum(1 for c in scan if not c["ok"]),
            "forced": sc_cls.get("forced", 0), "free": sc_cls.get("free", 0), "fail": sc_cls.get("fail", 0),
            "a1_cells": len(a1),
            "a1_all_fail": all(c["cls"] == "fail" and c["cond"] == 0 and c["e"] == 0 for c in a1),
            "forced_a_even": sum(1 for c in forced if c["A"] % 2 == 0),
            "forced_a_odd": sum(1 for c in forced if c["A"] % 2 == 1),
            "forced_distinct_d": len(set(c["d"] for c in forced)),
            "forced_d_min": min(c["d"] for c in forced), "forced_d_max": max(c["d"] for c in forced),
            "forced_a_min": min(c["A"] for c in forced), "forced_a_max": max(c["A"] for c in forced),
            "forced_distinct_primes": len(set(c["p"] for c in forced)),
            "forced_tail": [tail_f[0]["d"], tail_f[0]["p"], tail_f[0]["A"], tail_f[0]["R"], tail_f[0]["t"], tail_f[0]["e"]],
            "forced_tail_unique": len(tail_f) == 1,
            "free_tail": [tail_r[0]["d"], tail_r[0]["p"], tail_r[0]["A"], tail_r[0]["R"], tail_r[0]["t"], tail_r[0]["e"]],
            "free_tail_unique": len(tail_r) == 1,
            "forced_e_mod6_all_3": all(c["e"] % 6 == 3 for c in forced),
            "forced_e_counts_3_to_57": [forced_e.get(ev, 0) for ev in (3, 9, 15, 21, 27, 33, 39, 45, 51, 57)],
            "forced_N0": sum(1 for c in forced if c["N"] == 0),
            "forced_Nge1": sum(1 for c in forced if c["N"] >= 1),
            "free_e_mod6_all_0": all(c["e"] % 6 == 0 for c in free),
            "free_e_min": min(c["e"] for c in free), "free_e_max": max(c["e"] for c in free),
            "free_e_ge6": all(c["e"] >= 6 for c in free),
            "free_N_min": min(c["N"] for c in free), "free_N_max": max(c["N"] for c in free),
            "free_e6_count": free_e.get(6, 0), "free_distinct_e": len(free_e),
        },
        "d1_cells": {
            "cells": len(d1), "all_forced": all(c["cls"] == "forced" for c in d1),
            "all_cond1": all(c["cond"] == 1 for c in d1),
            "all_R_p_minus_2": all(c["R"] == c["p"] - 2 for c in d1),
            "all_law_ok": all(c["ok"] for c in d1), "law_bad": sum(1 for c in d1 if not c["ok"]),
        },
        "a2_partition": {
            "cells": len(a2), "forced": a2_cls.get("forced", 0), "free": a2_cls.get("free", 0),
            "fail": a2_cls.get("fail", 0), "forced_d1": len(d1), "forced_d_ge2": len(proper),
            "forced_per_prime_hist": {str(k): fhist.get(k, 0) for k in sorted(fhist)},
            "primes_with_proper_forced": len(primes_proper),
            "proper_forced_cells": len(proper),
            "primes_no_proper_forced": len(primes) - len(primes_proper),
            "top_forced_counts_top5": [[p, n] for n, p in top5],
        },
        "prior_t2244": {
            "atlas_sha256": atlas_sha, "primes": len(mst), "total_S": total_S,
            "s_mismatch_primes": s_mis, "non_exception_mismatch_primes": n_mis,
            "cells_checked": len(a2), "mismatches": 0 if (s_mis == 0 and n_mis == 0) else 1,
        },
        "min_split_order": {
            "forced": mcls.get("forced", 0), "free": mcls.get("free", 0), "fail": mcls.get("fail", 0),
            "forced_proper": fmin_proper, "forced_eq_pm1": fmin_pm1,
        },
        "rows_a2_sha256": rows_sha,
    }

    if got != expected:
        for key in sorted(set(got) | set(expected)):
            if got.get(key) != expected.get(key):
                fails.append("expected mismatch on %r: got %r expected %r" % (key, got.get(key), expected.get(key)))

    pre = [
        ("primes", len(primes) == 257),
        ("scan cells", len(scan) == 3011),
        ("scan forced/free/fail", (sc_cls.get("forced"), sc_cls.get("free"), sc_cls.get("fail")) == (281, 784, 1946)),
        ("forced parity", (got["d2_pm1_scan"]["forced_a_even"], got["d2_pm1_scan"]["forced_a_odd"]) == (184, 97)),
        ("forced ranges", (got["d2_pm1_scan"]["forced_distinct_d"], got["d2_pm1_scan"]["forced_d_min"],
                          got["d2_pm1_scan"]["forced_d_max"], got["d2_pm1_scan"]["forced_a_min"],
                          got["d2_pm1_scan"]["forced_a_max"], got["d2_pm1_scan"]["forced_distinct_primes"]) == (22, 2, 62, 11, 996, 155)),
        ("forced tail", got["d2_pm1_scan"]["forced_tail"] == [62, 683, 11, 3, 0, 3]),
        ("free tail", got["d2_pm1_scan"]["free_tail"] == [64, 1601, 25, 6, 0, 6]),
        ("forced e small", got["d2_pm1_scan"]["forced_e_counts_3_to_57"] == [20, 21, 20, 5, 8, 10, 3, 8, 7, 6]),
        ("forced N", (got["d2_pm1_scan"]["forced_N0"], got["d2_pm1_scan"]["forced_Nge1"]) == (20, 261)),
        ("free e/N", (got["d2_pm1_scan"]["free_e_min"], got["d2_pm1_scan"]["free_e_max"],
                      got["d2_pm1_scan"]["free_N_min"], got["d2_pm1_scan"]["free_N_max"],
                      got["d2_pm1_scan"]["free_e6_count"]) == (6, 498, 1, 83, 183)),
        ("a2 partition", (got["a2_partition"]["forced"], got["a2_partition"]["free"], got["a2_partition"]["fail"]) == (538, 784, 1689)),
        ("a2 hist", got["a2_partition"]["forced_per_prime_hist"] == {"1": 102, "2": 95, "3": 15, "4": 38, "5": 2, "6": 2, "8": 1, "9": 1, "10": 1}),
        ("proper forced", (got["a2_partition"]["primes_with_proper_forced"], got["a2_partition"]["proper_forced_cells"],
                           got["a2_partition"]["primes_no_proper_forced"]) == (155, 281, 102)),
        ("top primes", got["a2_partition"]["top_forced_counts_top5"][:3] == [[1777, 10], [1801, 9], [1753, 8]]),
        ("prior S(p)", (got["prior_t2244"]["total_S"], got["prior_t2244"]["s_mismatch_primes"],
                        got["prior_t2244"]["non_exception_mismatch_primes"]) == (1322, 0, 0)),
        ("min split order", (got["min_split_order"]["forced"], got["min_split_order"]["free"],
                             got["min_split_order"]["forced_proper"], got["min_split_order"]["forced_eq_pm1"]) == (52, 205, 52, 0)),
    ]
    for name, ok in pre:
        if not ok:
            fails.append("prereg failed: " + name)

    dt = time.time() - t0
    if dt > 120:
        fails.append("verifier took %.2f s" % dt)
    if fails:
        sys.stderr.write("FAIL T-2325 (%d issues, %.2f s)\n" % (len(fails), dt))
        for f in fails[:20]:
            sys.stderr.write(" - %s\n" % f)
        print(json.dumps({"status": "FAIL_T2325", "verified": False, "failures": fails[:10]}, separators=(",", ":")))
        return 1
    sys.stderr.write("PASS T-2325 verifier: 257 primes, 3,011 cells, 0 law failures; d2..p-1 281/784/1946; "
                     "A>=2 partition 538/784/1689; prior S(p) 1322 exceptions 0 mismatches; expected=%d bytes; %.2f s\n"
                     % (len(exp_raw), dt))
    print(json.dumps(got, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    base = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    sys.exit(main(base))
