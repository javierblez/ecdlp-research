#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8019 (coprime power-map bijection).

Checks over small prime fields and positive k with gcd(k,p-1)=1:
  x -> x^k bijective; unique k-th roots; sum reindexing for additive monoid
  values; injectivity and 0^k = 0.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json
import math


def main():
    violations = 0
    primes = [101, 257, 509, 1009]
    bijective_checks = unique_root_checks = reindex_checks = zero_checks = 0
    for p in primes:
        ks = [k for k in range(1, 21) if math.gcd(k, p - 1) == 1]
        for k in ks:
            images = [pow(x, k, p) for x in range(p)]
            if len(set(images)) == p:
                bijective_checks += 1
            else:
                violations += 1
            roots = {}
            for x in range(p):
                y = pow(x, k, p)
                roots.setdefault(y, []).append(x)
            if all(len(roots[a]) == 1 for a in range(p)):
                unique_root_checks += 1
            else:
                violations += 1
            # Sum reindexing for f(t) = (t^2 + 3*t) mod p as additive monoid Z.
            lhs = sum((pow(x, k, p) * pow(x, k, p) + 3 * pow(x, k, p)) % p for x in range(p))
            rhs = sum((y * y + 3 * y) % p for y in range(p))
            if lhs == rhs:
                reindex_checks += 1
            else:
                violations += 1
            if pow(0, k, p) == 0:
                zero_checks += 1
            else:
                violations += 1
    out = {
        "task": "T-8019",
        "ok": violations == 0 and bijective_checks > 0,
        "violations": violations,
        "primes_checked": len(primes),
        "bijective_power_map_checks": bijective_checks,
        "unique_root_checks": unique_root_checks,
        "sum_reindex_checks": reindex_checks,
        "zero_fixed_checks": zero_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8019 power-map bijection verifier: synthetic small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
