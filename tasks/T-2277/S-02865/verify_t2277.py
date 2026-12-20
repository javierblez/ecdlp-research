#!/usr/bin/env python3
"""T-2277 root-count excess margins verifier (stdlib only, own code).

For every prime p in [201,2000] and d=2..12 with d | p-1, A=(p-1)/d:
R_A = |{x in F_p^*: x^A=1, (x+1)^A=(-1)^A}| = deg gcd(X^A-1,(X+1)^A-(-1)^A)
(X^A-1 is separable since p does not divide A, so root count = gcd degree).
Computed two independent ways: direct counting over F_p^* and primitive-root
index counting (x=g^i has x^A=1 iff d | i). Excess e = R_A - 2*[3|A].
Checks e>=0 everywhere, failure (e=0) counts/lists, minimum positive margins
and full minimizer lists for d=2..5, d=6 zero-margin cells, and that every
failure has e=0 (R=0 if t=0, R=2 if t=2). Matches shipped rows_t2277.json
when present. Prints one compact JSON line.
"""
import json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))

PRED_FAILURES = {
    "2": [], "3": [], "4": [], "5": [],
    "6": [223, 271, 277],
    "7": [211, 337, 491],
    "8": [233, 241, 409, 577, 761],
    "9": [433, 523, 541, 577],
    "10": [211, 281, 311, 401, 421, 431, 491, 541, 631, 911, 991, 1181, 1531],
    "11": [397, 727, 947, 1123, 1409],
    "12": [229, 241, 277, 313, 337, 349, 421, 433, 613, 661, 733, 757, 769,
           877, 1009, 1069, 1201, 1453, 1549, 1669, 1741],
}
PRED_MARGINS = {"2": 51, "3": 24, "4": 9, "5": 6}
PRED_MINIMIZERS = {  # [p, A, R, t] as pre-registered
    "2": [[211, 105, 53, 2]],
    "3": [[211, 70, 24, 0], [241, 80, 24, 0]],
    "4": [[233, 58, 9, 0]],
    "5": [[211, 42, 8, 2], [311, 62, 6, 0]],
}

def primes(lo, hi):
    sieve = [True] * (hi + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(hi ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, hi + 1, i):
                sieve[j] = False
    return [p for p in range(lo, hi + 1) if sieve[p]]

def prim_root(p):
    phi = p - 1; n = phi; fac = set(); q = 2
    while q * q <= n:
        if n % q == 0:
            fac.add(q)
            while n % q == 0:
                n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        fac.add(n)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in fac):
            return g
    raise ValueError(p)

def scan():
    rows = []  # [p, d, A, R, t, e]
    for p in primes(201, 2000):
        g = prim_root(p)
        powers = []; v = 1
        for _ in range(p - 1):
            powers.append(v); v = v * g % p
        for d in range(2, 13):
            if (p - 1) % d:
                continue
            A = (p - 1) // d
            target = 1 if A % 2 == 0 else p - 1
            r_direct = sum(1 for x in range(1, p)
                           if pow(x, A, p) == 1 and pow(x + 1, A, p) == target)
            r_index = sum(1 for i in range(0, p - 1, d)
                          if pow(powers[i] + 1, A, p) == target)
            assert r_direct == r_index, (p, d, r_direct, r_index)
            t = 2 if A % 3 == 0 else 0
            rows.append([p, d, A, r_direct, t, r_direct - t])
    return rows

def main():
    t0 = time.time()
    rows = scan()
    rows_path = os.path.join(HERE, "rows_t2277.json")
    if os.path.exists(rows_path):
        shipped = json.load(open(rows_path))
        assert shipped["rows"] == rows, "rows mismatch"
    per_d = {}
    for d in range(2, 13):
        sub = [r for r in rows if r[1] == d]
        fails = [r[0] for r in sub if r[5] == 0]
        pos = [r for r in sub if r[5] > 0]
        mine = min(r[5] for r in pos)
        per_d[str(d)] = {
            "cells": len(sub),
            "failures": fails,
            "min_pos_e": mine,
            "minimizers": [[r[0], r[2], r[3], r[4]] for r in pos if r[5] == mine],
            "min_e": min(r[5] for r in sub),
        }
    checks = {
        "cells_984": len(rows) == 984,
        "e_nonneg_all": all(r[5] >= 0 for r in rows),
        "failure_lists_exact": all(per_d[d]["failures"] == PRED_FAILURES[d]
                                   for d in PRED_FAILURES),
        "failure_total_54": sum(len(v["failures"]) for v in per_d.values()) == 54,
        "margins_exact": all(per_d[d]["min_pos_e"] == PRED_MARGINS[d]
                             for d in PRED_MARGINS),
        "minimizer_lists_exact": all(per_d[d]["minimizers"] == PRED_MINIMIZERS[d]
                                     for d in PRED_MINIMIZERS),
        "d6_zero_cells_exact": [r[:5] for r in rows if r[1] == 6 and r[5] == 0]
            == [[223, 6, 37, 0, 0], [271, 6, 45, 2, 2], [277, 6, 46, 0, 0]],
        "failures_all_e0_R_eq_t": all(r[3] == r[4] for r in rows if r[5] == 0),
    }
    out = {
        "task": "T-2277",
        "verdict": "supports" if all(checks.values()) else "refutes",
        "cells": len(rows),
        "per_d": {d: {"cells": v["cells"], "n_fail": len(v["failures"]),
                      "failures": v["failures"], "min_pos_e": v["min_pos_e"],
                      "minimizers_d2_5": v["minimizers"] if int(d) <= 5 else None}
                  for d, v in per_d.items()},
        "checks": checks,
        "extra_minimizer": [271, 90, 26, 2],
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))
    print(f"verify_t2277: elapsed={time.time()-t0:.2f}s cells={len(rows)}",
          file=sys.stderr)

if __name__ == "__main__":
    main()
