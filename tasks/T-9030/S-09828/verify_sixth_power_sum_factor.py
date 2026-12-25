#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for
a^6 + b^6 = (a^2+b^2)*(a^4-a^2*b^2+b^4).
Checks exact integer pairs in [-10,10] and modular instances for primes
101,1009,10007; emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import random


def lhs(a, b):
    return a ** 6 + b ** 6


def rhs(a, b):
    return (a * a + b * b) * (a ** 4 - a * a * b * b + b ** 4)


def main():
    violations = 0
    int_total = int_ok = 0
    for a in range(-10, 11):
        for b in range(-10, 11):
            int_total += 1
            if lhs(a, b) == rhs(a, b):
                int_ok += 1
            else:
                violations += 1
    mod_total = mod_ok = 0
    for p in (101, 1009, 10007):
        rng = random.Random(873200 + p)
        for _ in range(1000):
            a = rng.randrange(p)
            b = rng.randrange(p)
            mod_total += 1
            if lhs(a, b) % p == rhs(a, b) % p:
                mod_ok += 1
            else:
                violations += 1
    out = {
        "task": "T-9030",
        "integer_pairs_total": int_total,
        "integer_pairs_ok": int_ok,
        "modular_tuples_total": mod_total,
        "modular_tuples_ok": mod_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": violations == 0 and int_ok == int_total and mod_ok == mod_total,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("Sixth-power sum factorization verifier.")
    print(f"integer={int_ok}/{int_total}, modular={mod_ok}/{mod_total}, violations={violations}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)


if __name__ == "__main__":
    main()
