#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8017 (finite geometric sums).

Checks over small prime fields (x != 1 handled separately):
  geomSum n x * (x-1) == x^n - 1; closed form; vanishing when x^n=1;
  geomSum n 1 == n; geomSum n 2 == 2^n - 1.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json


def geom_sum(n, x, p):
    acc = 0
    cur = 1
    for _ in range(n):
        acc = (acc + cur) % p
        cur = (cur * x) % p
    return acc


def main():
    violations = 0
    primes = [101, 257, 509, 1009]
    ring_checks = closed_checks = vanish_checks = one_checks = two_checks = 0
    for p in primes:
        for n in [0, 1, 2, 3, 5, 7, 11, 17]:
            for x in [0, 1, 2, 3, 5, 7, p - 1]:
                gs = geom_sum(n, x, p)
                if (gs * (x - 1) - (pow(x, n, p) - 1)) % p != 0:
                    violations += 1
                ring_checks += 1
                if (x - 1) % p != 0:
                    closed = ((pow(x, n, p) - 1) * pow((x - 1) % p, -1, p)) % p
                    if gs != closed:
                        violations += 1
                    closed_checks += 1
                if x % p != 1 and pow(x, n, p) == 1:
                    if gs != 0:
                        violations += 1
                    vanish_checks += 1
            if geom_sum(n, 1, p) != n % p:
                violations += 1
            one_checks += 1
            if geom_sum(n, 2, p) != (pow(2, n, p) - 1) % p:
                violations += 1
            two_checks += 1
    out = {
        "task": "T-8017",
        "ok": violations == 0 and ring_checks > 0,
        "violations": violations,
        "primes_checked": len(primes),
        "ring_identity_checks": ring_checks,
        "closed_form_checks": closed_checks,
        "vanishing_checks": vanish_checks,
        "geom_sum_one_checks": one_checks,
        "geom_sum_two_checks": two_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8017 geometric sum verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
