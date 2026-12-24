#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7819: primitive roots, generator order,
and power periodicity/injectivity in prime fields ZMod p.

Checks all 15 primes p in [2..47], verifying existence of primitive roots,
exact order p-1, divisibility criterion g^k == 1 iff (p-1) | k, injectivity on
[0, p-1), periodicity g^(k + m*(p-1)) == g^k, and coprime-power generator
characterization (counting phi(p-1) primitive roots per prime).
Emits flat timing-free scalar ECDLP_RESULT_JSON. Pure finite-field algebra;
no named curves and no ECDLP complexity or security claim.
"""
import json
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def mult_order(a: int, p: int) -> int:
    val = a % p
    k = 1
    while val != 1:
        val = (val * a) % p
        k += 1
    return k


def main() -> None:
    primes = [p for p in range(2, 48) if is_prime(p)]
    violations = 0
    primitive_roots_total = 0
    order_checks = 0
    divisibility_checks = 0
    injectivity_pair_checks = 0
    periodicity_checks = 0
    coprime_gen_checks = 0

    for p in primes:
        phi_p = p - 1
        units = list(range(1, p))
        prim_roots = [g for g in units if mult_order(g, p) == phi_p]
        primitive_roots_total += len(prim_roots)

        # Existence and totient count
        expected_count = sum(1 for k in range(1, phi_p + 1) if math.gcd(k, phi_p) == 1)
        if not prim_roots or len(prim_roots) != expected_count:
            violations += 1

        # Verify every primitive root generates all units and has order p-1
        for g in prim_roots:
            order_checks += 1
            generated = [pow(g, n, p) for n in range(phi_p)]
            if sorted(generated) != units:
                violations += 1
            if mult_order(g, p) != phi_p:
                violations += 1

        # Pick canonical smallest primitive root g0 for exhaustive power checks
        g0 = prim_roots[0]
        pows = [pow(g0, n, p) for n in range(phi_p)]

        # Divisibility criterion: g0^k == 1 iff (p-1) | k for k in [0..3*(p-1)]
        for k in range(0, 3 * phi_p + 1):
            divisibility_checks += 1
            if (pow(g0, k, p) == 1) != (k % phi_p == 0):
                violations += 1

        # Injectivity on [0, p-1)
        for m in range(phi_p):
            for n in range(phi_p):
                injectivity_pair_checks += 1
                if (pows[m] == pows[n]) != (m == n):
                    violations += 1

        # Periodicity: g0^(k + m*(p-1)) == g0^k
        for k in range(phi_p):
            for m in range(4):
                periodicity_checks += 1
                if pow(g0, k + m * phi_p, p) != pows[k]:
                    violations += 1

        # Coprime-power generator characterization for k in [0..p-2]
        prim_set = set(prim_roots)
        for k in range(phi_p):
            coprime_gen_checks += 1
            gk = pow(g0, k, p)
            if (gk in prim_set) != (math.gcd(k, phi_p) == 1):
                violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "prime_min": min(primes),
        "prime_max": max(primes),
        "primitive_roots_found": primitive_roots_total,
        "order_checks": order_checks,
        "divisibility_checks": divisibility_checks,
        "injectivity_pair_checks": injectivity_pair_checks,
        "periodicity_checks": periodicity_checks,
        "coprime_gen_checks": coprime_gen_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7819 primitive-root verifier: primes p in [2..47].")
    print(
        f"primes={len(primes)} prim_roots={primitive_roots_total} "
        f"div_checks={divisibility_checks} inj_pairs={injectivity_pair_checks} "
        f"violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
