#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8112 (binomial identities).

Checks over small integer n and prime moduli:
  binomial theorem coefficients, sum C(n,k)=2^n, alternating sum 0 for n>0,
  symmetry C(n,n-k)=C(n,k), Vandermonde convolution.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json
import math


def binom(n, k):
    return math.comb(n, k)


def main():
    violations = 0
    binom_theorem_checks = sum_checks = alt_checks = sym_checks = vander_checks = 0
    for n in range(0, 13):
        # binomial theorem at a=2,b=3 over integers
        lhs = (2 + 3) ** n
        rhs = sum(binom(n, k) * (2 ** k) * (3 ** (n - k)) for k in range(n + 1))
        if lhs == rhs:
            binom_theorem_checks += 1
        else:
            violations += 1
        # sum C(n,k)=2^n
        if sum(binom(n, k) for k in range(n + 1)) == 2 ** n:
            sum_checks += 1
        else:
            violations += 1
        # alternating sum
        alt = sum(((-1) ** k) * binom(n, k) for k in range(n + 1))
        if alt == (1 if n == 0 else 0):
            alt_checks += 1
        else:
            violations += 1
        # symmetry for all k <= n
        if all(binom(n, n - k) == binom(n, k) for k in range(n + 1)):
            sym_checks += 1
        else:
            violations += 1
        # binomial theorem in ZMod p for primes 101,257,509,1009
        for p in [101, 257, 509, 1009]:
            lhs_p = pow(2 + 3, n, p)
            rhs_p = sum(binom(n, k) * pow(2, k, p) * pow(3, n - k, p)
                        for k in range(n + 1)) % p
            if lhs_p != rhs_p:
                violations += 1
    # Vandermonde for all m,n <= 12 and r <= m+n
    for m in range(13):
        for n in range(13):
            for r in range(m + n + 1):
                lhs = binom(m + n, r)
                rhs = sum(binom(m, k) * binom(n, r - k)
                          for k in range(r + 1) if 0 <= k <= m and 0 <= r - k <= n)
                if lhs == rhs:
                    vander_checks += 1
                else:
                    violations += 1
    out = {
        "task": "T-8112",
        "ok": violations == 0 and vander_checks > 0,
        "violations": violations,
        "n_max": 12,
        "binomial_theorem_checks": binom_theorem_checks,
        "choose_sum_two_pow_checks": sum_checks,
        "alternating_sum_checks": alt_checks,
        "choose_symmetry_checks": sym_checks,
        "vandermonde_checks": vander_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8112 binomial identities verifier: integer and small prime-modulus checks.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
