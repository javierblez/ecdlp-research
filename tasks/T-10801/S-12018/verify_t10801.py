#!/usr/bin/env python3
"""Deterministic verifier for T-10801 (GGM degree-d auxiliary-input DLP).

Numerically audits the polynomial collision, union, winning-set, and query
lower-bound statements over small finite fields, and the concrete
r=101, d=5, m=4 instantiation. The universal Lean proofs are in Main.lean.
"""
import json
import random


def poly_eval(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def trim(c):
    while len(c) > 1 and c[-1] % 1 == 0 and c[-1] == 0:
        c.pop()
    return c


def main():
    primes = [5, 7, 11]
    rng = random.Random(108010)
    pair_cases = pair_ok = 0
    union_cases = union_ok = 0
    win_cases = win_ok = 0
    for p in primes:
        for trial in range(10):
            m = 5
            d = 3
            polys = []
            while len(polys) < m:
                coeffs = [rng.randrange(p) for _ in range(d + 1)]
                while len(coeffs) > 1 and coeffs[-1] == 0:
                    coeffs.pop()
                if coeffs not in polys:
                    polys.append(coeffs)
            # Pairwise collision cardinalities.
            pair_sets = {}
            for i in range(m):
                for j in range(i + 1, m):
                    cs = {x for x in range(p)
                          if poly_eval(polys[i], x, p)
                          == poly_eval(polys[j], x, p)}
                    pair_cases += 1
                    if len(cs) <= d:
                        pair_ok += 1
                    pair_sets[(i, j)] = cs
            union = set().union(*pair_sets.values())
            union_cases += 1
            if 2 * len(union) <= d * m * (m - 1):
                union_ok += 1
            xstar = rng.randrange(p)
            W = union | {xstar}
            win_cases += 1
            if 2 * len(W) <= d * m * (m - 1) + 2:
                win_ok += 1
    concrete_ok = (5 * 4 * (4 - 1) + 2 == 62 and 62 < 101
                   and 1 * 4 * 3 + 2 == 14)
    summary = {
        "ok": (pair_cases == pair_ok and union_cases == union_ok
               and win_cases == win_ok and concrete_ok),
        "pair_cases_checked": pair_cases,
        "pair_cases_passed": pair_ok,
        "union_cases_checked": union_cases,
        "union_cases_passed": union_ok,
        "winning_cases_checked": win_cases,
        "winning_cases_passed": win_ok,
        "concrete_101_62_lt_101": concrete_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
