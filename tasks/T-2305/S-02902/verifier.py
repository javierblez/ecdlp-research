#!/usr/bin/env python3
r"""Fresh stdlib verifier for T-2305 (independent implementation).

Recomputes from scratch (not importing producer.py):
  * all 3,011 divisor cells p in [201,2000], d | p-1, 2 <= d <= p-1, A=(p-1)/d
  * S_A = {x in F_p : x^A = 1, (x+1)^A = (-1)^A}
  * closure under sigma(x)=-1-x and tau(x)=1/x and full orbit decomposition
    by BFS under the two generators
  * orbit sizes in {2,3,6}, size-3 orbit iff C=[2^A=(-1)^A mod p],
    size-2 orbit iff T=[3|A], R = 6k + 3C + 2T
  * census: (C,T) counts, R mod 6 counts, k histogram, totals, max-k cells,
    260 profiles and their bijection with R values
then compares the recomputed compact JSON with reproduce.expected and the
recomputed per-cell rows with rows.json. Exits 0 on PASS, 1 on FAIL.
"""
import hashlib
import json
import os
import sys
import time
from collections import deque

P_LO, P_HI = 201, 2000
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
    S = []
    for x in range(p):
        if (pow(x, A, p) == 1) and (pow(x + 1, A, p) == sgn):
            S.append(x)
    Sset = set(S)
    # closure under the two generators
    for x in S:
        if ((-1 - x) % p) not in Sset:
            return None, "not closed under sigma"
        if pow(x, p - 2, p) not in Sset:
            return None, "not closed under tau"
    # BFS orbit decomposition under sigma and tau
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
    return (p, d, A, R, n6, C, T, n6, n3, n2), None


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
    if len(cells) != 3011:
        failures.append("cell enumeration gave %d != 3011" % len(cells))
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
    if n == 0:
        print("FAIL:", failures[:5])
        return 1
    ct = {k: sum(1 for r in recomputed if (r[5], r[6]) == k) for k in ((0, 0), (0, 1), (1, 0), (1, 1))}
    rm6 = {m: sum(1 for r in recomputed if r[3] % 6 == m) for m in range(6)}
    khist_count = {}
    for r in recomputed:
        khist_count[r[4]] = khist_count.get(r[4], 0) + 1
    kmax = max(khist_count)
    hist = [khist_count.get(k, 0) for k in range(kmax + 1)]
    prof_count = {}
    for r in recomputed:
        key = (r[4], r[5], r[6])
        prof_count[key] = prof_count.get(key, 0) + 1
    profs = sorted(prof_count)
    R_of = {}
    for (k, C, T) in profs:
        R_of.setdefault(6 * k + 3 * C + 2 * T, []).append((k, C, T))
    Rset = set(r[3] for r in recomputed)
    bijective = (all(len(v) == 1 for v in R_of.values()) and len(R_of) == len(Rset) == len(profs))
    maxk_cells = sorted([r[0], r[1], r[2], r[3]] for r in recomputed if r[4] == kmax)

    got = {
        "task": "T-2305",
        "status": "PASS_T2305",
        "verified": True,
        "cells": n,
        "primes": len(set(r[0] for r in recomputed)),
        "zero_mismatch": True,
        "ct_counts": [ct[(0, 0)], ct[(0, 1)], ct[(1, 0)], ct[(1, 1)]],
        "rmod6_counts": [rm6[0], rm6[2], rm6[3], rm6[5]],
        "k0_count": khist_count.get(0, 0),
        "distinct_k": len(khist_count),
        "k_histogram_0_to_83": hist,
        "sum_k": sum(r[4] for r in recomputed),
        "sum_R": sum(r[3] for r in recomputed),
        "size6_orbits": sum(r[7] for r in recomputed),
        "size3_orbits": sum(r[8] for r in recomputed),
        "size2_orbits": sum(r[9] for r in recomputed),
        "total_orbits": sum(r[7] + r[8] + r[9] for r in recomputed),
        "max_k": kmax,
        "max_k_cells_p_d_A_R": maxk_cells,
        "distinct_R_values": len(Rset),
        "distinct_profiles": len(profs),
        "profile_R_bijection": bijective,
        "profiles": ["%d,%d,%d,%d" % (k, C, T, prof_count[(k, C, T)]) for (k, C, T) in profs],
        "rows_sha256": hashlib.sha256(rows_raw).hexdigest(),
    }

    # exact equality with reproduce.expected
    if got != expected:
        for key in sorted(set(got) | set(expected)):
            if got.get(key) != expected.get(key):
                failures.append("expected mismatch on key %r: got %r expected %r" % (key, got.get(key), expected.get(key)))

    # pre-registered census (from T-2305 statement)
    prereg = {
        "ct_counts": [1759, 971, 173, 108],
        "rmod6_counts": [1759, 971, 173, 108],
        "k0_count": 1966,
        "distinct_k": 84,
        "sum_k": 16754,
        "sum_R": 103525,
        "size3_orbits": 281,
        "size2_orbits": 1079,
        "total_orbits": 18114,
        "max_k": 83,
        "max_k_cells_p_d_A_R": [[1997, 2, 998, 498], [1999, 2, 999, 500]],
        "distinct_R_values": 260,
        "distinct_profiles": 260,
    }
    for key, val in prereg.items():
        if got[key] != val:
            failures.append("prereg mismatch on %s: got %r expected %r" % (key, got[key], val))
    prereg_hist = [1966,204,117,64,46,45,36,35,27,23,27,20,24,17,7,18,13,11,18,11,10,9,9,9,7,10,6,6,11,2,7,9,9,7,6,6,7,4,4,3,3,4,4,4,3,4,5,1,3,4,2,5,1,6,4,2,1,3,2,4,5,4,3,3,3,4,4,5,2,3,3,3,4,2,4,1,2,4,4,3,2,2,4,2]
    if got["k_histogram_0_to_83"] != prereg_hist:
        failures.append("prereg k histogram mismatch")

    dt = time.time() - t0
    if dt > 120:
        failures.append("verifier took %.2f s (>120 s)" % dt)
    if failures:
        sys.stderr.write("FAIL (%d issues, %.2f s)\n" % (len(failures), dt))
        for f in failures[:20]:
            sys.stderr.write(" - %s\n" % f)
        print(json.dumps({"status": "FAIL_T2305", "verified": False,
                          "failures": failures[:10]}, separators=(",", ":")))
        return 1
    sys.stderr.write("PASS T-2305 verifier: %d cells, %d primes, 0 mismatches; expected=%d bytes (<%d); %.2f s\n"
                     % (n, got["primes"], len(exp_raw), MAX_EXPECTED_BYTES, dt))
    # compact final JSON on stdout (matches reproduce.expected)
    print(json.dumps(got, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    base = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "out")
    sys.exit(main(base))
