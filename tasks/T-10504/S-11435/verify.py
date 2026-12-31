#!/usr/bin/env python3
"""Independent deterministic verifier for ECDLP.R1106.H1 (pure standard Python).

Checks the three Nat identities on exhaustive small ranges plus randomized
large-range checks. Does not execute any submitted code. Prints a single JSON
object on the final stdout line.
"""
import json
import random
import sys


def part1(q: int) -> bool:
    return 2 * (q * (q - 1) // 2) == q * (q - 1)


def part2(q: int, r: int) -> bool:
    # The implication is vacuous when the hypothesis fails.
    if q < 1 or q * (q - 1) + 2 < r:
        return True
    return q * q + 2 >= r + q


def part3(k: int, q: int, r: int) -> bool:
    # The implication is vacuous when the hypothesis fails.
    if k < 1 or k * (q * (q - 1) + 2) < 2 * r:
        return True
    return k * q * q + 2 * k >= 2 * r


def main() -> int:
    violations = 0
    checked = 0

    # Exhaustive small ranges.
    for q in range(0, 200):
        checked += 1
        if not part1(q):
            violations += 1
        for r in range(0, 400):
            checked += 1
            if not part2(q, r):
                violations += 1
            for k in range(0, 80):
                checked += 1
                if not part3(k, q, r):
                    violations += 1

    # Randomized larger checks, including values near boundaries.
    rng = random.Random(20261231)
    for _ in range(20000):
        q = rng.choice([rng.randint(0, 100000), rng.randint(0, 10 ** 18)])
        r = rng.choice([rng.randint(0, 100000), rng.randint(0, 10 ** 30)])
        k = rng.choice([rng.randint(0, 100000), rng.randint(0, 10 ** 18)])
        checked += 1
        if not part1(q):
            violations += 1
        checked += 1
        if not part2(q, r):
            violations += 1
        checked += 1
        if not part3(k, q, r):
            violations += 1

    # Boundary values: q=0,1,2,3; k=0,1,2,3,7; r=0,1,2,3,5,100.
    for q in (0, 1, 2, 3):
        for r in (0, 1, 2, 3, 5, 100):
            for k in (0, 1, 2, 3, 7):
                checked += 1
                if not part1(q):
                    violations += 1
                checked += 1
                if not part2(q, r):
                    violations += 1
                checked += 1
                if not part3(k, q, r):
                    violations += 1

    ok = violations == 0
    if ok:
        print("ECDLP_RESULT_JSON: {\"ok\":true}")
    else:
        print("ECDLP_RESULT_JSON: " + json.dumps({"ok": False, "violations": violations, "checked": checked}))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
