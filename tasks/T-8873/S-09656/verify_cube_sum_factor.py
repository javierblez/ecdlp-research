#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the three-variable cube-of-sum
factorization: (x+y+z)^3 - x^3 - y^3 - z^3 = 3(x+y)(y+z)(z+x).
Checks exact integer triples in [-15,15] and modular instances for primes
101,1009,10007; emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import random


def lhs(x, y, z):
    return (x + y + z) ** 3 - x ** 3 - y ** 3 - z ** 3


def rhs(x, y, z):
    return 3 * (x + y) * (y + z) * (z + x)


def main():
    violations = 0
    int_total = int_ok = 0
    for x in range(-15, 16):
        for y in range(-15, 16):
            for z in range(-15, 16):
                int_total += 1
                if lhs(x, y, z) == rhs(x, y, z):
                    int_ok += 1
                else:
                    violations += 1
    mod_total = mod_ok = 0
    for p in (101, 1009, 10007):
        rng = random.Random(873600 + p)
        for _ in range(1000):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            mod_total += 1
            if lhs(x, y, z) % p == rhs(x, y, z) % p:
                mod_ok += 1
            else:
                violations += 1
    out = {
        "task": "T-8873",
        "integer_triples_total": int_total,
        "integer_triples_ok": int_ok,
        "modular_tuples_total": mod_total,
        "modular_tuples_ok": mod_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": violations == 0 and int_ok == int_total and mod_ok == mod_total,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("Cube-of-sum factorization verifier.")
    print(f"integer={int_ok}/{int_total}, modular={mod_ok}/{mod_total}, violations={violations}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)


if __name__ == "__main__":
    main()
