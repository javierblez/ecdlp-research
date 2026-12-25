#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for octavic cyclotomic factorization:
x^8 + x^4 + 1 = (x^2+x+1)(x^2-x+1)(x^4-x^2+1).
Checks exact integers in [-50,50] and modular random values for primes
101,1009,10007; emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import random


def lhs(x):
    return x ** 8 + x ** 4 + 1


def rhs(x):
    return (x * x + x + 1) * (x * x - x + 1) * (x ** 4 - x * x + 1)


def main():
    total_int = 0
    ok_int = 0
    for x in range(-50, 51):
        total_int += 1
        if lhs(x) == rhs(x):
            ok_int += 1
    rng = random.Random(9914)
    total_mod = 0
    ok_mod = 0
    for p in (101, 1009, 10007):
        for _ in range(1000):
            x = rng.randrange(p)
            total_mod += 1
            if lhs(x) % p == rhs(x) % p:
                ok_mod += 1
    ok = (ok_int == total_int and ok_mod == total_mod)
    out = {
        "task": "T-8981",
        "integer_values_ok": ok_int,
        "integer_values_total": total_int,
        "modular_values_ok": ok_mod,
        "modular_values_total": total_mod,
        "no_named_curve_or_security_claim": True,
        "violations": 0 if ok else 1,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
