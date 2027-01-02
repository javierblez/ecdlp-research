#!/usr/bin/env python3
"""Deterministic verifier for T-11113 (Shoup GGM CDH lower bound Lean core).

Exhaustively checks the finite-field combinatorial bounds for small prime
fields, random-family union bounds, and the arithmetic query lower bounds.
"""
import json
import random


def add(a, b, p):
    return (a + b) % p


def mul(a, b, p):
    return (a * b) % p


def linear_collision_count(a1, b1, c1, a2, b2, c2, p):
    cnt = 0
    for x in range(p):
        for y in range(p):
            if (a1 + b1 * x + c1 * y - a2 - b2 * x - c2 * y) % p == 0:
                cnt += 1
    return cnt


def bilinear_win_count(a, b, c, p):
    cnt = 0
    for x in range(p):
        for y in range(p):
            if (x * y - a - b * x - c * y) % p == 0:
                cnt += 1
    return cnt


def bad_set_size(p, family):
    S = set()
    m = len(family)
    for i in range(m):
        a1, b1, c1 = family[i]
        for j in range(i + 1, m):
            a2, b2, c2 = family[j]
            if family[i] == family[j]:
                continue
            for x in range(p):
                for y in range(p):
                    if (a1 + b1 * x + c1 * y - a2 - b2 * x - c2 * y) % p == 0:
                        S.add((x, y))
        for x in range(p):
            for y in range(p):
                if (x * y - a1 - b1 * x - c1 * y) % p == 0:
                    S.add((x, y))
    return len(S)


def main():
    linear_checks = bilinear_checks = union_checks = fraction_checks = 0
    violations = 0
    # Exhaustive linear pair-collision and bilinear bounds on F_2, F_3, F_5.
    for p in (2, 3, 5):
        triples = [(a, b, c) for a in range(p) for b in range(p)
                   for c in range(p)]
        for t1 in triples:
            for t2 in triples:
                if t1 == t2:
                    continue
                cnt = linear_collision_count(*t1, *t2, p)
                linear_checks += 1
                if cnt > p:
                    violations += 1
        for a, b, c in triples:
            cnt = bilinear_win_count(a, b, c, p)
            bilinear_checks += 1
            if cnt > 2 * p - 1:
                violations += 1
    # Union bound on deterministic random families.
    rng = random.Random(11130)
    for p in (2, 3, 5, 7):
        for m in range(0, 6):
            for _ in range(8):
                family = [tuple(rng.randrange(p) for _ in range(3))
                          for _ in range(m)]
                bsz = bad_set_size(p, family)
                lhs = 2 * bsz
                rhs1 = m * (m - 1) * p + 2 * m * (2 * p - 1)
                rhs2 = m * (m + 3) * p
                union_checks += 1
                if not (lhs <= rhs1 and lhs <= rhs2):
                    violations += 1
    # Fraction query lower-bound arithmetic implications on a small grid.
    for r in range(1, 13):
        for m in range(0, 10):
            rhs2 = m * (m + 3) * r
            for bad in range(0, 7):
                if 2 * bad > rhs2:
                    continue
                for q in range(1, 6):
                    for pp in range(1, 6):
                        if q * bad >= pp * r * r:
                            fraction_checks += 1
                            if q * m * (m + 3) < 2 * pp * r:
                                violations += 1
    # Special integer-fraction p=q=1 case: 2|B| >= r^2 => m(m+3)>=r.
    for r in range(1, 25):
        for m in range(0, 20):
            if m * (m + 3) * r < r * r:
                continue
            for bad in range(0, r * r):
                if 2 * bad >= r * r and 2 * bad <= m * (m + 3) * r:
                    fraction_checks += 1
                    if m * (m + 3) < r:
                        violations += 1
    out = {
        "task": "T-11113",
        "ok": violations == 0,
        "linear_checks": linear_checks,
        "bilinear_checks": bilinear_checks,
        "union_checks": union_checks,
        "fraction_checks": fraction_checks,
        "violations": violations,
    }
    print(json.dumps(out, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
