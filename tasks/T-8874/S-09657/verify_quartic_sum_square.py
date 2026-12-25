#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the quartic sum square identity:
x^4 + y^4 + (x+y)^4 = 2*(x^2 + x*y + y^2)^2.
Checks exact integer pairs in [-20,20] and modular instances for primes
101,1009,10007; emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import random


def lhs(x, y):
    return x ** 4 + y ** 4 + (x + y) ** 4


def rhs(x, y):
    return 2 * (x * x + x * y + y * y) ** 2


def main():
    violations = 0
    int_total = int_ok = 0
    for x in range(-20, 21):
        for y in range(-20, 21):
            int_total += 1
            if lhs(x, y) == rhs(x, y):
                int_ok += 1
            else:
                violations += 1
    mod_total = mod_ok = 0
    for p in (101, 1009, 10007):
        rng = random.Random(873700 + p)
        for _ in range(1000):
            x = rng.randrange(p)
            y = rng.randrange(p)
            mod_total += 1
            if lhs(x, y) % p == rhs(x, y) % p:
                mod_ok += 1
            else:
                violations += 1
    out = {
        "task": "T-8874",
        "integer_pairs_total": int_total,
        "integer_pairs_ok": int_ok,
        "modular_tuples_total": mod_total,
        "modular_tuples_ok": mod_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": violations == 0 and int_ok == int_total and mod_ok == mod_total,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("Quartic sum square identity verifier.")
    print(f"integer={int_ok}/{int_total}, modular={mod_ok}/{mod_total}, violations={violations}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)


if __name__ == "__main__":
    main()
