#!/usr/bin/env python3
"""Verify T-9499 (ECDLP.R973J0.H3): Crandall folding commutation with j=0 beta-orbit cube x^3 mod p.

Checks:
  1. p | (omega^3 - 1) given p | (omega^2 + omega + 1)
  2. p | ((omega*(q*M + r))^3 - (q*c + r)^3) given p = M - c and p | (omega^2 + omega + 1)

Deterministic, pure-stdlib, <1s, SEED=9499.
Prints ECDLP_RESULT_JSON on the final stdout line.
"""

import json
import random


def check_case(p, M, c, omega, q, r):
    """Return True if both divisibility claims hold for the given integers."""
    assert p == M - c, f"p={p} != M-c={M - c}"
    assert (omega * omega + omega + 1) % p == 0, (
        f"p={p} does not divide omega^2+omega+1={omega*omega+omega+1}"
    )
    claim1 = (omega ** 3 - 1) % p == 0
    lhs = (omega * (q * M + r)) ** 3
    rhs = (q * c + r) ** 3
    claim2 = (lhs - rhs) % p == 0
    return claim1 and claim2


def main():
    random.seed(9499)
    violations = 0
    tested = 0

    # Construct cases: pick omega, let D = omega^2 + omega + 1, pick p | D,
    # then pick M = p + c for arbitrary c.
    omegas = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
              -2, -3, -4, -5, -6, -7, -8, -9, -10]
    for omega in omegas:
        D = omega * omega + omega + 1
        # p = D itself always divides D
        p = D
        for c in [1, 2, 3, 5, 7, 11, 13, 17, 19, 23]:
            M = p + c
            for _ in range(50):
                q = random.randint(-100, 100)
                r = random.randint(-100, 100)
                ok = check_case(p, M, c, omega, q, r)
                tested += 1
                if not ok:
                    violations += 1
                    print(f"VIOLATION: p={p} M={M} c={c} omega={omega} q={q} r={r}")

    # Pseudo-Mersenne j=0 primes p = 2^k - c with known omega
    # p=7, omega=2 (2^2+2+1=7)
    for c, omega in [(3, 2), (3, 4)]:
        for k in [4, 5, 6, 7, 8]:
            p = 2**k - c
            if (omega * omega + omega + 1) % p != 0:
                continue
            M = 2**k
            for _ in range(30):
                q = random.randint(-50, 50)
                r = random.randint(-50, 50)
                ok = check_case(p, M, c, omega, q, r)
                tested += 1
                if not ok:
                    violations += 1
                    print(f"VIOLATION PM: p={p} k={k} c={c} omega={omega} q={q} r={r}")

    # Adversarial edge cases
    edge_cases = [
        (7, 10, 3, 2, 0, 0),      # p=7, omega=2, q=r=0
        (7, 10, 3, 2, 1, -1),     # q=1, r=-1
        (13, 16, 3, 3, -7, 13),   # p=13, omega=3
        (13, 16, 3, 9, 100, -50), # p=13, omega=9 (9^2+9+1=91=7*13)
        (-7, -10, -3, 2, 3, 4),   # negative p
        (3, 6, 3, 1, 0, 0),       # p=3, omega=1 (1+1+1=3)
        (1, 5, 4, 0, 99, -99),    # p=1 divides everything
        (7, 10, 3, 2, 10**6, -10**6),  # large q, r
    ]
    for p, M, c, omega, q, r in edge_cases:
        ok = check_case(p, M, c, omega, q, r)
        tested += 1
        if not ok:
            violations += 1
            print(f"VIOLATION edge: p={p} M={M} c={c} omega={omega} q={q} r={r}")

    result = {"ok": violations == 0, "tested": tested, "violations": violations}
    print(f"ECDLP_RESULT_JSON: {json.dumps(result)}")


if __name__ == "__main__":
    main()
