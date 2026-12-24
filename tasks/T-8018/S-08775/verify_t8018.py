#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8018 (Eisenstein norm form).

Checks over integer pairs and small prime fields:
  eNorm multiplicativity, eMul associativity/identity, integer nonnegativity,
  and eNorm=0 iff both coordinates vanish.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json
import random


def enorm(a, b, p=None):
    if p is None:
        return a * a - a * b + b * b
    return (a * a - a * b + b * b) % p


def emul(x, y, p=None):
    a, b = x
    c, d = y
    r1 = a * c - b * d
    r2 = a * d + b * c - b * d
    if p is None:
        return (r1, r2)
    return (r1 % p, r2 % p)


def main():
    violations = 0
    rng = random.Random(80182026)
    int_norm_checks = int_mul_checks = int_assoc_checks = int_id_checks = 0
    int_nonneg_checks = int_zero_checks = 0
    for _ in range(200):
        a = rng.randrange(-100, 101)
        b = rng.randrange(-100, 101)
        c = rng.randrange(-100, 101)
        d = rng.randrange(-100, 101)
        e = rng.randrange(-100, 101)
        f = rng.randrange(-100, 101)
        na = enorm(a, b)
        nb = enorm(c, d)
        prod = emul((a, b), (c, d))
        if na * nb != enorm(prod[0], prod[1]):
            violations += 1
        int_mul_checks += 1
        if na < 0:
            violations += 1
        int_nonneg_checks += 1
        if (na == 0) != ((a == 0) and (b == 0)):
            violations += 1
        int_zero_checks += 1
        if emul(emul((a, b), (c, d)), (e, f)) != emul((a, b), emul((c, d), (e, f))):
            violations += 1
        int_assoc_checks += 1
        if emul((1, 0), (a, b)) != (a, b) or emul((a, b), (1, 0)) != (a, b):
            violations += 1
        int_id_checks += 1
    primes = [101, 257, 509, 1009]
    field_mul_checks = field_assoc_checks = field_id_checks = 0
    for p in primes:
        for _ in range(50):
            a, b, c, d, e, f = [rng.randrange(p) for _ in range(6)]
            prod = emul((a, b), (c, d), p)
            if (enorm(a, b, p) * enorm(c, d, p)) % p != enorm(prod[0], prod[1], p):
                violations += 1
            field_mul_checks += 1
            if emul(emul((a, b), (c, d), p), (e, f), p) != emul((a, b), emul((c, d), (e, f), p), p):
                violations += 1
            field_assoc_checks += 1
            if emul((1, 0), (a, b), p) != (a, b) or emul((a, b), (1, 0), p) != (a, b):
                violations += 1
            field_id_checks += 1
    out = {
        "task": "T-8018",
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "int_norm_mul_checks": int_mul_checks,
        "int_assoc_checks": int_assoc_checks,
        "int_identity_checks": int_id_checks,
        "int_nonneg_checks": int_nonneg_checks,
        "int_zero_iff_checks": int_zero_checks,
        "field_norm_mul_checks": field_mul_checks,
        "field_assoc_checks": field_assoc_checks,
        "field_identity_checks": field_id_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8018 Eisenstein norm verifier: integer pairs and synthetic small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
