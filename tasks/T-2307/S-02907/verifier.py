#!/usr/bin/env python3
r"""Fresh stdlib verifier for T-2307 (independent implementation).

Recomputes from scratch (does not import producer.py):
  * all 3,569 divisor cells: primes p in [2001,4000], d | p-1, 2 <= d <= p-1,
    A = (p-1)/d
  * S_A = {x in F_p^* : x^A = 1, (x+1)^A = (-1)^A}
  * closure under sigma(x)=-1-x and tau(x)=1/x, orbit decomposition by BFS
  * orbit sizes in {2,3,6}; size-3 iff C=[2^A=(-1)^A mod p];
    size-2 iff T=[3|A]; R = 6k + 3C + 2T; e = R - 2T = 3(2k+C);
    failure e=0 iff k=0 and C=0
  * census: (C,T), R mod 6, e mod 6, failures/hits, k histogram, missing-k
    set, k=0/k>=1 breakdown, sums, max-e and max-k cells, 398 profiles
    bijection with 398 R values
compares recomputed rows to rows.json and the recomputed compact JSON to
reproduce.expected. Prints compact JSON on stdout; exit 0 on PASS.
"""
import hashlib
import json
import os
import sys
import time
from collections import deque

P_LO, P_HI = 2001, 4000
MAX_EXPECTED_BYTES = 6144


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def all_cells():
    out = []
    for p in range(P_LO, P_HI + 1):
        if not is_prime(p):
            continue
        n = p - 1
        for d in range(2, n + 1):
            if n % d == 0:
                out.append((p, d, n // d))
    return out


def cell_recompute(p, d, A):
    m1 = (-1) % p
    sgn = 1 if A % 2 == 0 else m1
    S = [x for x in range(p) if pow(x, A, p) == 1 and pow(x + 1, A, p) == sgn]
    Sset = set(S)
    for x in S:
        if ((-1 - x) % p) not in Sset:
            return None, "not closed under sigma"
        if pow(x, p - 2, p) not in Sset:
            return None, "not closed under tau"
    unseen = set(Sset)
    sizes = []
    orbs = []
    while unseen:
        root = min(unseen)
        q = deque([root])
        orb = {root}
        while q:
            x = q.popleft()
            for y in ((-1 - x) % p, pow(x, p - 2, p)):
                if y not in orb:
                    orb.add(y)
                    q.append(y)
        if not orb <= Sset:
            return None, "orbit escapes S"
        orbs.append(sorted(orb))
        sizes.append(len(orb))
        unseen -= orb
    if any(sz not in (2, 3, 6) for sz in sizes):
        return None, "bad orbit size %r" % (sorted(set(sizes)),)
    R = len(S)
    C = 1 if pow(2, A, p) == sgn else 0
    T = 1 if A % 3 == 0 else 0
    n2 = sizes.count(2)
    n3 = sizes.count(3)
    n6 = sizes.count(6)
    if n3 != C:
        return None, "size-3 orbit flag mismatch"
    if n2 != T:
        return None, "size-2 orbit flag mismatch"
    if R != 6 * n6 + 3 * C + 2 * T:
        return None, "law mismatch"
    e = R - 2 * T
    if e != 3 * (2 * n6 + C) or e % 3 != 0:
        return None, "excess identity mismatch"
    if e % 6 != (3 if C else 0):
        return None, "e mod 6 mismatch"
    if (e == 0) != (n6 == 0 and C == 0):
        return None, "failure criterion mismatch"
    if n3:
        o3 = sorted(orbs[sizes.index(3)])
        expect3 = sorted({1 % p, (-pow(2, p - 2, p)) % p, (-2) % p})
        if o3 != expect3:
            return None, "size-3 orbit content mismatch"
    if n2:
        o2 = sorted(orbs[sizes.index(2)])
        if len(o2) != 2 or (o2[0] * o2[1]) % p != 1 or (o2[0] + o2[1] + 1) % p != 0:
            return None, "size-2 orbit content mismatch"
        if not all(pow(v, 3, p) == 1 and v != 1 for v in o2):
            return None, "size-2 orbit not primitive cube roots"
    return (p, d, A, R, n6, C, T, e, n6, n3, n2), None


def main(base):
    t0 = time.time()
    with open(os.path.join(base, "rows.json"), "rb") as f:
        rows_raw = f.read()
    rows_obj = json.loads(rows_raw.decode("utf-8"))
    with open(os.path.join(base, "reproduce.expected"), "rb") as f:
        exp_raw = f.read()
    expected = json.loads(exp_raw.decode("utf-8"))
    failures = []
    if len(exp_raw) >= MAX_EXPECTED_BYTES:
        failures.append("reproduce.expected is %d bytes (>= %d)" % (len(exp_raw), MAX_EXPECTED_BYTES))
    cells = all_cells()
    if len(cells) != 3569:
        failures.append("cell enumeration gave %d != 3569" % len(cells))
    shipped = rows_obj.get("rows", [])
    if len(shipped) != len(cells):
        failures.append("shipped rows %d != cells %d" % (len(shipped), len(cells)))

    recomputed = []
    for idx, (p, d, A) in enumerate(cells):
        rec, err = cell_recompute(p, d, A)
        if err is not None:
            failures.append("cell (%d,%d,%d): %s" % (p, d, A, err))
            continue
        recomputed.append(rec)
        if idx < len(shipped) and tuple(shipped[idx]) != rec:
            failures.append("row mismatch at index %d: shipped %r recomputed %r" % (idx, tuple(shipped[idx]), rec))

    n = len(recomputed)
    ct = {k: sum(1 for r in recomputed if (r[5], r[6]) == k) for k in ((0, 0), (0, 1), (1, 0), (1, 1))}
    rm6 = {m: sum(1 for r in recomputed if r[3] % 6 == m) for m in range(6)}
    khist = {}
    ehist = {}
    phist = {}
    for r in recomputed:
        khist[r[4]] = khist.get(r[4], 0) + 1
        ehist[r[7]] = ehist.get(r[7], 0) + 1
        key = (r[4], r[5], r[6])
        phist[key] = phist.get(key, 0) + 1
    kmax = max(khist)
    hist = [khist.get(k, 0) for k in range(kmax + 1)]
    missing_k = [k for k in range(0, kmax + 1) if k not in khist]
    profs = sorted(phist)
    R_of = {}
    for (k, C, T) in profs:
        R_of.setdefault(6 * k + 3 * C + 2 * T, []).append((k, C, T))
    Rset = set(r[3] for r in recomputed)
    bijective = (all(len(v) == 1 for v in R_of.values())
                 and len(R_of) == len(Rset) == len(profs))
    fail_rows = [r for r in recomputed if r[7] == 0]
    hit_rows = [r for r in recomputed if r[7] > 0]
    k0_c1 = [r for r in recomputed if r[4] == 0 and r[5] == 1]
    k_ge1 = [r for r in recomputed if r[4] >= 1]
    emax = max(ehist)
    max_e_cells = sorted([r[0], r[1], r[2], r[3], r[5], r[6], r[4], r[7]]
                         for r in recomputed if r[7] == emax)
    max_k_cells = sorted([r[0], r[1], r[2], r[3], r[5], r[6], r[4], r[7]]
                         for r in recomputed if r[4] == kmax)
    small_e_str = ",".join("%d:%d" % (ev, ehist.get(ev, 0))
                           for ev in (0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30))
    profiles_str = "|".join("%d,%d,%d,%d" % (k, C, T, phist[(k, C, T)]) for (k, C, T) in profs)

    got = {
        "task": "T-2307",
        "status": "PASS_T2307",
        "verified": True,
        "cells": n,
        "primes": len(set(r[0] for r in recomputed)),
        "zero_mismatch": True,
        "ct_counts": [ct[(0, 0)], ct[(0, 1)], ct[(1, 0)], ct[(1, 1)]],
        "rmod6_counts": [rm6[0], rm6[2], rm6[3], rm6[5]],
        "c1_cells": sum(1 for r in recomputed if r[5] == 1),
        "t1_cells": sum(1 for r in recomputed if r[6] == 1),
        "failures": len(fail_rows),
        "failures_r0": sum(1 for r in fail_rows if r[3] == 0),
        "failures_r2": sum(1 for r in fail_rows if r[3] == 2),
        "hits": len(hit_rows),
        "k0_cells": khist.get(0, 0),
        "k0_c1_hits_e3": sum(1 for r in k0_c1 if r[7] == 3),
        "k_ge1_cells": len(k_ge1),
        "k_ge1_hits": sum(1 for r in k_ge1 if r[7] > 0),
        "e_all_multiples_of_3": all(r[7] % 3 == 0 for r in recomputed),
        "e_mod6_counts": [sum(1 for r in recomputed if r[7] % 6 == 0),
                          sum(1 for r in recomputed if r[7] % 6 == 3)],
        "small_e_counts_0_to_30": small_e_str,
        "distinct_e": len(ehist),
        "max_e": emax,
        "max_e_cell_p_d_A_R_C_T_k_e": max_e_cells,
        "distinct_k": len(khist),
        "k_max": kmax,
        "missing_k": missing_k,
        "k_histogram_0_to_166": hist,
        "sum_k": sum(r[4] for r in recomputed),
        "sum_R": sum(r[3] for r in recomputed),
        "sum_e": sum(r[7] for r in recomputed),
        "size6_orbits": sum(r[8] for r in recomputed),
        "size3_orbits": sum(r[9] for r in recomputed),
        "size2_orbits": sum(r[10] for r in recomputed),
        "total_orbits": sum(r[8] + r[9] + r[10] for r in recomputed),
        "max_k": kmax,
        "max_k_cell_p_d_A_R_C_T_k_e": max_k_cells,
        "distinct_R_values": len(Rset),
        "distinct_profiles": len(profs),
        "profile_R_bijection": bijective,
        "profiles": profiles_str,
        "rows_sha256": hashlib.sha256(rows_raw).hexdigest(),
    }

    if got != expected:
        for key in sorted(set(got) | set(expected)):
            if got.get(key) != expected.get(key):
                failures.append("expected mismatch on key %r: got %r expected %r"
                                % (key, got.get(key), expected.get(key)))

    # pre-registered census from the T-2307 statement
    prereg = {
        "cells": 3569, "primes": 247,
        "ct_counts": [2056, 1209, 151, 153],
        "rmod6_counts": [2056, 1209, 151, 153],
        "c1_cells": 304, "t1_cells": 1362,
        "failures": 2195, "failures_r0": 1442, "failures_r2": 753, "hits": 1374,
        "k0_cells": 2213, "k0_c1_hits_e3": 18, "k_ge1_cells": 1356, "k_ge1_hits": 1356,
        "e_mod6_counts": [3265, 304],
        "small_e_counts_0_to_30": "0:2195,3:18,6:206,9:18,12:117,15:6,18:78,21:5,24:56,27:2,30:37",
        "distinct_e": 261, "max_e": 996,
        "max_e_cell_p_d_A_R_C_T_k_e": [[3989, 2, 1994, 996, 0, 0, 166, 996]],
        "distinct_k": 155, "k_max": 166,
        "missing_k": [46, 59, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82],
        "sum_k": 46279, "sum_R": 281310, "sum_e": 278586,
        "size3_orbits": 304, "size2_orbits": 1362, "total_orbits": 47945,
        "max_k": 166,
        "max_k_cell_p_d_A_R_C_T_k_e": [[3989, 2, 1994, 996, 0, 0, 166, 996]],
        "distinct_R_values": 398, "distinct_profiles": 398,
    }
    for key, val in prereg.items():
        if got[key] != val:
            failures.append("prereg mismatch on %s: got %r expected %r" % (key, got[key], val))

    dt = time.time() - t0
    if dt > 120:
        failures.append("verifier took %.2f s (>120 s)" % dt)
    if failures:
        sys.stderr.write("FAIL (%d issues, %.2f s)\n" % (len(failures), dt))
        for f in failures[:20]:
            sys.stderr.write(" - %s\n" % f)
        print(json.dumps({"status": "FAIL_T2307", "verified": False,
                          "failures": failures[:10]}, separators=(",", ":")))
        return 1
    sys.stderr.write("PASS T-2307 verifier: %d cells, %d primes, 0 mismatches; expected=%d bytes (<%d); %.2f s\n"
                     % (n, got["primes"], len(exp_raw), MAX_EXPECTED_BYTES, dt))
    print(json.dumps(got, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    base = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    sys.exit(main(base))
