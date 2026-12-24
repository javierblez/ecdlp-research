#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7866 (Frobenius additivity & binomial divisibility).

Verifies over small prime fields ZMod p:
1. (x + y)^p = x^p + y^p and (x + y)^(p^n) = x^(p^n) + y^(p^n) across all pairs (x, y) in F_p^2
   for primes p in {2, 3, 5, 7, 11, 13, 17, 19} and exponents n in {1, 2, 3}.
2. p | C(p, k) and C(p, k) = 0 mod p for all 0 < k < p across all primes p <= 97.
3. p | C(p^n, k) for all 0 < k < p^n across (p, n) in {(2,1..6), (3,1..4), (5,1..3), (7,1..3), (11,1..2)}.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No named curves; no ECDLP security claim.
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


def main():
    violations = 0

    # 1. Frobenius & iterated Frobenius additivity in ZMod p
    frob_primes = [2, 3, 5, 7, 11, 13, 17, 19]
    frob_pair_checks = 0
    iter_frob_checks = 0
    for p in frob_primes:
        for x in range(p):
            for y in range(p):
                lhs = pow((x + y) % p, p, p)
                rhs = (pow(x, p, p) + pow(y, p, p)) % p
                if lhs != rhs:
                    violations += 1
                frob_pair_checks += 1
                for n in (1, 2, 3):
                    pn = p ** n
                    if pow((x + y) % p, pn, p) != (pow(x, pn, p) + pow(y, pn, p)) % p:
                        violations += 1
                    iter_frob_checks += 1

    # 2. p | C(p, k) for all 0 < k < p across all primes p <= 97
    primes_97 = [p for p in range(2, 98) if is_prime(p)]
    choose_p_checks = 0
    for p in primes_97:
        for k in range(1, p):
            c = math.comb(p, k)
            if c % p != 0:
                violations += 1
            choose_p_checks += 1

    # 3. p | C(p^n, k) for all 0 < k < p^n
    prime_pow_cases = [
        (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
        (3, 1), (3, 2), (3, 3), (3, 4),
        (5, 1), (5, 2), (5, 3),
        (7, 1), (7, 2), (7, 3),
        (11, 1), (11, 2),
    ]
    choose_pn_checks = 0
    for p, n in prime_pow_cases:
        pn = p ** n
        for k in range(1, pn):
            if math.comb(pn, k) % p != 0:
                violations += 1
            choose_pn_checks += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "frob_primes_checked": len(frob_primes),
        "frob_pair_checks": frob_pair_checks,
        "iter_frob_checks": iter_frob_checks,
        "choose_p_primes_checked": len(primes_97),
        "choose_p_checks": choose_p_checks,
        "prime_pow_cases_checked": len(prime_pow_cases),
        "choose_pn_checks": choose_pn_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print(
        f"T-7866 Frobenius & binomial divisibility verifier: frob_pairs={frob_pair_checks}, "
        f"iter_frob={iter_frob_checks}, choose_p={choose_p_checks}, choose_pn={choose_pn_checks}, "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
