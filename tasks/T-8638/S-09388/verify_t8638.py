#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8638:
  1. Sophie Germain quartic factorization over Z and F_p:
     a^4 + 4*b^4 = (a^2 - 2*a*b + 2*b^2) * (a^2 + 2*a*b + 2*b^2)
  2. Cyclic cubic factorization over Z and F_p:
     (x + y + z)^3 = x^3 + y^3 + z^3 + 3*(x + y)*(y + z)*(z + x)
No named curves and no ECDLP complexity or security claim.
"""
import json
import random


def main() -> None:
    violations = 0

    # 1. Exact integer checks: a, b in [-60, 60]
    int_quartic_ok = 0
    int_quartic_sos_ok = 0
    int_factors_gt1_ok = 0
    for a in range(-60, 61):
        a2 = a * a
        a4 = a2 * a2
        for b in range(-60, 61):
            b2 = b * b
            lhs = a4 + 4 * b2 * b2
            f1 = a2 - 2 * a * b + 2 * b2
            f2 = a2 + 2 * a * b + 2 * b2
            if lhs == f1 * f2:
                int_quartic_ok += 1
            else:
                violations += 1
            s1 = (a - b) * (a - b) + b2
            s2 = (a + b) * (a + b) + b2
            if lhs == s1 * s2 and f1 == s1 and f2 == s2:
                int_quartic_sos_ok += 1
            else:
                violations += 1
            if a >= 2 and b >= 1:
                if f1 > 1 and f2 > 1:
                    int_factors_gt1_ok += 1
                else:
                    violations += 1

    # 2. Exact integer checks: x, y, z in [-12, 12]
    int_cubic_ok = 0
    int_cubic_zero_sum_ok = 0
    int_cubic_pair_cancel_ok = 0
    for x in range(-12, 13):
        x3 = x * x * x
        for y in range(-12, 13):
            y3 = y * y * y
            xy = x + y
            for z in range(-12, 13):
                s = xy + z
                lhs = s * s * s
                rhs = x3 + y3 + z * z * z + 3 * xy * (y + z) * (z + x)
                if lhs == rhs:
                    int_cubic_ok += 1
                else:
                    violations += 1
                if s == 0:
                    if x3 + y3 + z * z * z == 3 * x * y * z:
                        int_cubic_zero_sum_ok += 1
                    else:
                        violations += 1
                if xy == 0 or (y + z) == 0 or (z + x) == 0:
                    if lhs == x3 + y3 + z * z * z:
                        int_cubic_pair_cancel_ok += 1
                    else:
                        violations += 1

    # 3. Modular checks for primes 101, 1009, 10007 (1000 each identity per prime)
    primes = (101, 1009, 10007)
    rng = random.Random(20268638)
    mod_quartic_ok = 0
    mod_cubic_ok = 0
    mod_zero_sum_ok = 0

    for p in primes:
        for _ in range(1000):
            a = rng.randrange(p)
            b = rng.randrange(p)
            lhs = (pow(a, 4, p) + 4 * pow(b, 4, p)) % p
            f1 = (a * a - 2 * a * b + 2 * b * b) % p
            f2 = (a * a + 2 * a * b + 2 * b * b) % p
            if lhs == (f1 * f2) % p:
                mod_quartic_ok += 1
            else:
                violations += 1

        for _ in range(1000):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            lhs = pow((x + y + z) % p, 3, p)
            rhs = (
                pow(x, 3, p)
                + pow(y, 3, p)
                + pow(z, 3, p)
                + 3 * ((x + y) % p) * ((y + z) % p) * ((z + x) % p)
            ) % p
            if lhs == rhs:
                mod_cubic_ok += 1
            else:
                violations += 1

        for _ in range(200):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = (-x - y) % p
            if (pow(x, 3, p) + pow(y, 3, p) + pow(z, 3, p)) % p == (3 * x * y * z) % p:
                mod_zero_sum_ok += 1
            else:
                violations += 1

    res = {
        "int_cubic_ok": int_cubic_ok,
        "int_cubic_pair_cancel_ok": int_cubic_pair_cancel_ok,
        "int_cubic_zero_sum_ok": int_cubic_zero_sum_ok,
        "int_factors_gt1_ok": int_factors_gt1_ok,
        "int_quartic_ok": int_quartic_ok,
        "int_quartic_sos_ok": int_quartic_sos_ok,
        "mod_cubic_ok": mod_cubic_ok,
        "mod_quartic_ok": mod_quartic_ok,
        "mod_zero_sum_ok": mod_zero_sum_ok,
        "primes_verified": len(primes),
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
