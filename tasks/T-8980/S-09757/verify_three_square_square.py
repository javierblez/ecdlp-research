#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for
(x^2 + y^2 + z^2)^2 = (x^2 + y^2 - z^2)^2 + (2*x*z)^2 + (2*y*z)^2.
Checks exact integer triples in [-12,12] and modular random triples for
primes 101,1009,10007; emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import random


def lhs(x, y, z):
    return (x * x + y * y + z * z) ** 2


def rhs(x, y, z):
    return ((x * x + y * y - z * z) ** 2
            + (2 * x * z) ** 2 + (2 * y * z) ** 2)


def main():
    total_int = 0
    ok_int = 0
    for x in range(-12, 13):
        for y in range(-12, 13):
            for z in range(-12, 13):
                total_int += 1
                if lhs(x, y, z) == rhs(x, y, z):
                    ok_int += 1
    rng = random.Random(9912)
    total_mod = 0
    ok_mod = 0
    for p in (101, 1009, 10007):
        for _ in range(1000):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            total_mod += 1
            if lhs(x, y, z) % p == rhs(x, y, z) % p:
                ok_mod += 1
    ok = (ok_int == total_int and ok_mod == total_mod)
    out = {
        "task": "T-8980",
        "integer_triples_ok": ok_int,
        "integer_triples_total": total_int,
        "modular_triples_ok": ok_mod,
        "modular_triples_total": total_mod,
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
