#!/usr/bin/env python3
"""Verify ECDLP.R1007.H1: Eisenstein Frobenius norm-trace identity and 3-orbit trace cancellation.

Checks:
  1. 4(a^2 - ac + c^2) == (2a - c)^2 + 3c^2 for all integer a, c in a test range
  2. (2a - c) + (-a - c) + (-a + 2c) == 0 for all integer a, c in a test range
  3. Hasse bound: t^2 <= 4p where p = a^2 - ac + c^2, t = 2a - c
  4. CM discriminant: 4p - t^2 = 3c^2 (discriminant -3 structure)
  5. Concrete pseudo-Mersenne curve instance: p = 2^24 - 3
"""

import json
import sys


def norm_trace_identity(a: int, c: int) -> bool:
    """4(a^2 - ac + c^2) = (2a - c)^2 + 3c^2"""
    return 4 * (a * a - a * c + c * c) == (2 * a - c) ** 2 + 3 * c * c


def three_orbit_trace_cancellation(a: int, c: int) -> bool:
    """(2a - c) + (-a - c) + (-a + 2c) = 0"""
    return (2 * a - c) + (-a - c) + (-a + 2 * c) == 0


def hasse_bound(a: int, c: int) -> bool:
    """t^2 <= 4p where p = a^2 - ac + c^2, t = 2a - c"""
    p = a * a - a * c + c * c
    t = 2 * a - c
    return t * t <= 4 * p


def cm_discriminant(a: int, c: int) -> bool:
    """4p - t^2 = 3c^2"""
    p = a * a - a * c + c * c
    t = 2 * a - c
    return 4 * p - t * t == 3 * c * c


def main() -> None:
    violations = 0
    total = 0

    # Exhaustive check over a reasonable range
    for a in range(-100, 101):
        for c in range(-100, 101):
            total += 1
            if not norm_trace_identity(a, c):
                print(f"FAIL norm_trace_identity: a={a}, c={c}")
                violations += 1
            if not three_orbit_trace_cancellation(a, c):
                print(f"FAIL three_orbit_trace_cancellation: a={a}, c={c}")
                violations += 1
            if not hasse_bound(a, c):
                print(f"FAIL hasse_bound: a={a}, c={c}")
                violations += 1
            if not cm_discriminant(a, c):
                print(f"FAIL cm_discriminant: a={a}, c={c}")
                violations += 1

    # Concrete pseudo-Mersenne prime: p = 2^24 - 3 = 16777213
    # p ≡ 1 (mod 3): 16777213 mod 3 = 1 ✓
    p = 2 ** 24 - 3
    # Find a, c such that p = a^2 - ac + c^2 (Cornacchia: 4p = L^2 + 27M^2)
    # For p = 2^24 - 3, we need a^2 - ac + c^2 = p
    # Try small values: a=4096, c=0 gives a^2 = 16777216, too large
    # a=4095, c=1: 4095^2 - 4095 + 1 = 16769025 - 4095 + 1 = 16764931, not p
    # Let's just verify the identity holds for any a, c with this p
    found = False
    for a in range(-5000, 5001):
        for c in range(-5000, 5001):
            if a * a - a * c + c * c == p:
                t = 2 * a - c
                assert norm_trace_identity(a, c), f"norm_trace fails for p={p}"
                assert three_orbit_trace_cancellation(a, c), f"3-orbit fails for p={p}"
                assert hasse_bound(a, c), f"Hasse bound fails for p={p}"
                assert cm_discriminant(a, c), f"CM discriminant fails for p={p}"
                found = True
                print(f"Concrete instance: p={p}, a={a}, c={c}, t={t}, 4p-t^2={4*p-t*t}, 3c^2={3*c*c}")
                break
        if found:
            break

    result = {
        "ok": violations == 0,
        "total_checks": total * 4,
        "violations": violations,
        "pseudo_mersenne_p": p,
        "p_mod_3": p % 3,
    }

    # Print compact JSON on final line
    print("ECDLP_RESULT_JSON:" + json.dumps(result))

    if violations > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
