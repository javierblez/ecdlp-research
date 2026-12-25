#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9298:
three-dimensional Lagrange sum-of-squares product identity
(a^2+b^2+c^2)*(x^2+y^2+z^2) = (a*x+b*y+c*z)^2 + (a*y-b*x)^2 + (a*z-c*x)^2 + (b*z-c*y)^2
over exact integers a,b,c,x,y,z in [-3, 3] and Z/pZ for p in {101, 1009, 10007}.
"""

import json
import random
import sys
import time

SEED = 9298
INT_MIN = -3
INT_MAX = 3
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    int_checked = 0
    int_passed = 0
    int_cs_passed = 0
    int_orth_count = 0
    int_max_value = 0

    vals = tuple(range(INT_MIN, INT_MAX + 1))
    triples = [(u, v, w, u * u + v * v + w * w) for u in vals for v in vals for w in vals]

    for a, b, c, n1 in triples:
        for x, y, z, n2 in triples:
            int_checked += 1
            lhs = n1 * n2
            dot = a * x + b * y + c * z
            m1 = a * y - b * x
            m2 = a * z - c * x
            m3 = b * z - c * y
            dot2 = dot * dot
            rhs = dot2 + m1 * m1 + m2 * m2 + m3 * m3
            if lhs == rhs:
                int_passed += 1
            else:
                violations += 1
            if dot2 <= lhs:
                int_cs_passed += 1
            else:
                violations += 1
            if dot == 0:
                int_orth_count += 1
            if lhs > int_max_value:
                int_max_value = lhs

    rng = random.Random(SEED)
    mod_by_prime = {}
    mod_total_checked = 0
    mod_total_passed = 0

    for p in MOD_PRIMES:
        p_passed = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            a = rng.randrange(p)
            b = rng.randrange(p)
            c = rng.randrange(p)
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            mod_total_checked += 1
            lhs = ((a * a + b * b + c * c) % p) * ((x * x + y * y + z * z) % p) % p
            dot = (a * x + b * y + c * z) % p
            m1 = (a * y - b * x) % p
            m2 = (a * z - c * x) % p
            m3 = (b * z - c * y) % p
            rhs = (dot * dot + m1 * m1 + m2 * m2 + m3 * m3) % p
            if lhs == rhs:
                p_passed += 1
                mod_total_passed += 1
            else:
                violations += 1
        mod_by_prime[p] = p_passed

    elapsed_s = time.perf_counter() - t0
    print(f"[verify_t9298] elapsed_s={elapsed_s:.6f}", file=sys.stderr)

    result = {
        "task": "T-9298",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "int_sextuples_checked": int_checked,
        "int_sextuples_passed": int_passed,
        "int_cauchy_schwarz_passed": int_cs_passed,
        "int_orthogonal_count": int_orth_count,
        "int_max_value": int_max_value,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "mod_101_passed": mod_by_prime[101],
        "mod_1009_passed": mod_by_prime[1009],
        "mod_10007_passed": mod_by_prime[10007],
        "mod_total_checked": mod_total_checked,
        "mod_total_passed": mod_total_passed,
        "violations": violations,
        "ok": violations == 0 and int_passed == 117649 and mod_total_passed == 3000,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
