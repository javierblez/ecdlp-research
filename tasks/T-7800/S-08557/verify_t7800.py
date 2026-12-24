#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7800 finite-field point-count,
twist-sum, and CM supersingular theorems on synthetic curves over F_p,
p in [3..47].  Emits flat timing-free scalar ECDLP_RESULT_JSON."""
import json


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    primes = [p for p in range(3, 48) if is_prime(p)]
    violations = 0
    fiber_identity_checks = 0
    legendre_curve_checks = 0
    twist_curve_pairs = 0
    twist_nonsquare_checks = 0
    j1728_primes = 0
    j1728_curves = 0
    j0_primes = 0
    j0_curves = 0
    supersingular_checks = 0

    for p in primes:
        x3 = [(x * x * x) % p for x in range(p)]
        sq_count = [0] * p
        for y in range(p):
            sq_count[(y * y) % p] += 1
        chi = [0] * p
        for z in range(p):
            if z == 0:
                chi[z] = 0
            elif sq_count[z] > 0:
                chi[z] = 1
            else:
                chi[z] = -1
            fiber_identity_checks += 1
            if sq_count[z] != chi[z] + 1:
                violations += 1
        nonsquares = [d for d in range(1, p) if chi[d] == -1]

        def curve_count(a, b):
            total = 1
            for x in range(p):
                total += sq_count[(x3[x] + a * x + b) % p]
            return total

        # Exhaustive Legendre point-count identity over all nonsingular
        # short Weierstrass curves over F_p for every p in [3..47].
        for a in range(p):
            for b in range(p):
                disc = (4 * a * a * a + 27 * b * b) % p
                if disc == 0:
                    continue
                direct = curve_count(a, b)
                legendre = p + 1 + sum(chi[(x3[x] + a * x + b) % p] for x in range(p))
                legendre_curve_checks += 1
                if direct != legendre:
                    violations += 1
                # Twist sum law for every nonsquare d on this curve.
                for d in nonsquares:
                    at = (a * d * d) % p
                    bt = (b * d * d * d) % p
                    disc_t = (4 * at * at * at + 27 * bt * bt) % p
                    twist_nonsquare_checks += 1
                    if (disc != 0) != (disc_t != 0):
                        violations += 1
                    ct = curve_count(at, bt)
                    twist_curve_pairs += 1
                    if direct + ct != 2 * (p + 1):
                        violations += 1

        # CM j = 1728: p = 3 mod 4, all nonzero d, E: y^2 = x^3 - d*x.
        if p % 4 == 3:
            j1728_primes += 1
            for d in range(1, p):
                a = (-d) % p
                disc = (4 * a * a * a) % p
                if disc == 0:
                    violations += 1
                cnt = curve_count(a, 0)
                j1728_curves += 1
                supersingular_checks += 1
                if cnt != p + 1:
                    violations += 1

        # CM j = 0: p >= 5, p = 2 mod 3, all nonzero b, E: y^2 = x^3 + b.
        if p >= 5 and p % 3 == 2:
            j0_primes += 1
            for b in range(1, p):
                disc = (27 * b * b) % p
                if disc == 0:
                    violations += 1
                cnt = curve_count(0, b)
                j0_curves += 1
                supersingular_checks += 1
                if cnt != p + 1:
                    violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "prime_min": min(primes),
        "prime_max": max(primes),
        "fiber_identity_checks": fiber_identity_checks,
        "legendre_identity_curves_checked": legendre_curve_checks,
        "twist_curve_pairs_checked": twist_curve_pairs,
        "twist_nonsquare_checks": twist_nonsquare_checks,
        "j1728_primes_checked": j1728_primes,
        "j1728_curves_checked": j1728_curves,
        "j0_primes_checked": j0_primes,
        "j0_curves_checked": j0_curves,
        "supersingular_curve_checks": supersingular_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7800 verifier: synthetic curves over F_p, p in [3..47].")
    print("legendre curves:", legendre_curve_checks,
          "| twist curve/nonsquare checks:", twist_nonsquare_checks,
          "| j1728 curves:", j1728_curves,
          "| j0 curves:", j0_curves,
          "| fiber checks:", fiber_identity_checks,
          "| violations:", violations)
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
