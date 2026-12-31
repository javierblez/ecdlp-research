#!/usr/bin/env python3
"""Fresh deterministic verifier for ECDLP.R1014.H2.

Checks the two formalized inequalities

    6 * T * M >= r - 1
    3 * (T + M)^2 >= 2 * (r - 1)

for all natural numbers r, N6, T, M with r - 1 = 6 * N6 and T * M >= N6,
plus the real square-root corollary for r > 1.

Pure Python standard library, fixed seed, no external dependencies.
"""
import json
import math
import random

MODULUS = 1_000_000_007


def check_case(r, n6, t, m):
    """Return True iff both inequalities and the sqrt corollary hold."""
    if t * m < n6:
        return True  # hypothesis not met
    lhs1 = 6 * t * m
    rhs1 = r - 1
    lhs2 = 3 * (t + m) ** 2
    rhs2 = 2 * (r - 1)
    ok = lhs1 >= rhs1 and lhs2 >= rhs2
    # Also verify the exact algebraic identity behind the AM-GM step:
    # (t + m)^2 - 4*t*m = (t - m)^2 >= 0.
    ok = ok and ((t + m) ** 2 - 4 * t * m == (t - m) ** 2)
    # Real square-root corollary, checked in double precision with a
    # generous relative tolerance (the formal proof is exact).
    if r > 1:
        target = math.sqrt(2.0 * (r - 1) / 3.0)
        ok = ok and target <= (t + m) + 1e-9 * max(1.0, target)
    return ok


def main():
    checked = 0
    satisfied = 0
    failures = 0

    # 1. Exhaustive sweep over small parameters with 6 | (r - 1).
    for r in range(1, 301):
        if (r - 1) % 6 != 0:
            continue
        n6 = (r - 1) // 6
        for t in range(0, n6 + 4):
            for m in range(0, n6 + 4):
                checked += 1
                if t * m >= n6:
                    satisfied += 1
                if not check_case(r, n6, t, m):
                    failures += 1

    # 2. Seeded pseudo-random sample with larger r and boundary values.
    rng = random.Random(1014_02)
    for _ in range(20000):
        n6 = rng.randint(1, 10**9)
        r = 6 * n6 + 1
        if rng.random() < 0.5:
            # Near-boundary factorization of a multiple of n6.
            m = rng.randint(1, min(n6, 10**5))
            t = (n6 + m - 1) // m + rng.randint(0, 3)
        else:
            t = rng.randint(0, 10**6)
            m = rng.randint(0, 10**6)
        checked += 1
        if t * m >= n6:
            satisfied += 1
        if not check_case(r, n6, t, m):
            failures += 1

    # 3. Explicit tight examples: rectangular factorizations and squares.
    for n6 in [1, 2, 3, 4, 5, 6, 10, 12, 15, 16, 25, 36, 100, 999, 10**6]:
        r = 6 * n6 + 1
        for t in range(1, n6 + 1):
            if n6 % t == 0:
                m = n6 // t
                # boundary equality case T*M = N6
                checked += 1
                satisfied += 1
                if not check_case(r, n6, t, m):
                    failures += 1
        if n6 % 6 == 1:
            pass

    # Concrete prime-order j = 0 example: p = 2^7 - 1 = 127, curve
    # y^2 = x^3 + 7 has order 127? Verify r=127 => N6 = 21 satisfies
    # integer arithmetic with a balanced BSGS choice T=5, M=5.
    r_example = 7  # r = 7 => N6 = 1, 6 | (r - 1)
    n6_example = (r_example - 1) // 6
    checked += 1
    satisfied += 1
    if not check_case(r_example, n6_example, 1, 1):
        failures += 1

    ok = failures == 0
    result = {
        "ok": ok,
        "theorem": "ECDLP.R1014.H2",
        "checked_cases": checked,
        "hypothesis_satisfied_cases": satisfied,
        "failures": failures,
        "seed": 1014_02,
    }
    print(json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
