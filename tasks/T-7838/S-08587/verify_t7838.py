#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7838: Legendre-symbol
multiplicativity, Euler power criterion, nonzero-square value, first
supplementary law, and quadratic reciprocity (including p=1 mod 4 and
p=q=3 mod 4 corollaries) across all odd primes p <= 47.

Emits flat timing-free scalar ECDLP_RESULT_JSON. Pure number theory; no named
curves and no ECDLP complexity or security claim.
"""
import json


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def legendre(a: int, p: int) -> int:
    r = a % p
    if r == 0:
        return 0
    v = pow(r, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def main() -> None:
    primes = [p for p in range(3, 48) if is_prime(p)]
    violations = 0

    euler_checks = 0
    sq_checks = 0
    mul_checks = 0
    reciprocity_pairs = 0
    mod4_one_pairs = 0
    mod4_three_pairs = 0

    for p in primes:
        sqs = {(x * x) % p for x in range(1, p)}
        # Check Euler criterion, square characterization, and a^2 value
        for a in range(p):
            ls = legendre(a, p)
            euler_checks += 1
            if (ls % p) != pow(a, p // 2, p):
                violations += 1
            if a != 0:
                if (ls == 1) != (a in sqs):
                    violations += 1
                sq_checks += 1
                if legendre(a * a, p) != 1:
                    violations += 1

        # First supplementary law
        if legendre(-1, p) != ((-1) ** (p // 2)):
            violations += 1

        # Multiplicativity on deterministic grid
        grid = list(range(p)) if p <= 19 else list(range(0, p, 2))
        for a in grid:
            la = legendre(a, p)
            for b in grid:
                mul_checks += 1
                if legendre(a * b, p) != la * legendre(b, p):
                    violations += 1

    # Quadratic reciprocity across all ordered pairs of distinct odd primes
    for p in primes:
        for q in primes:
            if p == q:
                continue
            reciprocity_pairs += 1
            lpq = legendre(p, q)
            lqp = legendre(q, p)
            sign = (-1) ** ((p // 2) * (q // 2))
            if lpq * lqp != sign:
                violations += 1
            if p % 4 == 1:
                mod4_one_pairs += 1
                if lpq != lqp:
                    violations += 1
            elif p % 4 == 3 and q % 4 == 3:
                mod4_three_pairs += 1
                if lpq != -lqp:
                    violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "odd_primes_checked": len(primes),
        "euler_checks": euler_checks,
        "sq_checks": sq_checks,
        "mul_checks": mul_checks,
        "reciprocity_pairs": reciprocity_pairs,
        "mod4_one_pairs": mod4_one_pairs,
        "mod4_three_pairs": mod4_three_pairs,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7838 Legendre symbol & quadratic reciprocity verifier: odd primes p <= 47.")
    print(
        f"primes={len(primes)} euler={euler_checks} mul={mul_checks} "
        f"reciprocity_pairs={reciprocity_pairs} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
