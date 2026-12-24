#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed freshman's dream /
Frobenius and prime binomial divisibility formalization over small primes."""
import json
import math

PRIMES = (101, 251, 509, 1009)
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main():
    violations = 0
    primes_tested = 0
    binomial_ok = 0
    binomial_total = 0
    fresh_ok = 0
    iter_ok = 0
    sum_ok = 0
    weird_probable_prime_case = 0
    for p in PRIMES:
        if not is_probable_prime(p):
            violations += 1
            continue
        primes_tested += 1
        for k in range(1, p):
            binomial_total += 1
            if math.comb(p, k) % p == 0:
                binomial_ok += 1
            else:
                violations += 1
        for x in range(0, min(p, 20)):
            for y in range(0, min(p, 20)):
                if pow((x + y) % p, p, p) == (pow(x, p, p) + pow(y, p, p)) % p:
                    fresh_ok += 1
                else:
                    violations += 1
                for n in (1, 2, 3):
                    exp = p ** n
                    if pow((x + y) % p, exp, p) == (pow(x, exp, p) + pow(y, exp, p)) % p:
                        iter_ok += 1
                    else:
                        violations += 1
        # finite sum test mod p
        for m in range(1, 8):
            vals = [(3 * i * i + 5 * i + 1) % p for i in range(m)]
            lhs = pow(sum(vals) % p, p, p)
            rhs = sum(pow(v, p, p) for v in vals) % p
            if lhs == rhs:
                sum_ok += 1
            else:
                violations += 1
    out = {
        "proposal": "freshman_dream",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "primes_prime_ok": primes_tested,
        "binomial_divisibility_checks_ok": binomial_ok,
        "binomial_divisibility_checks_total": binomial_total,
        "freshman_dream_cases_ok": fresh_ok,
        "iterated_frobenius_cases_ok": iter_ok,
        "finite_sum_frobenius_cases_ok": sum_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and primes_tested == len(PRIMES)
            and binomial_ok == binomial_total
        ),
    }
    print("Freshman's dream/Frobenius proposal preflight verifier over small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
