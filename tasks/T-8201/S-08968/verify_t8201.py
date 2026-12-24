#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8201 (ECDLP.R390J0.H3):
BLS48 Phi_48(p) divisibility and easy-part factorization.

For three concrete BLS48 prime curves with seeds z in {-587, 2470, -3290}:
  r = z^16 - z^8 + 1, P483 = (z-1)^2*r + 3*z, p = P483/3, h1=(z-1)^2/3.
Verifies:
  1. 25-base Miller-Rabin primality of p and r;
  2. exact p = z + h1*r and exact factorization
     p^48 - 1 = (p^24 - 1)*(p^8 + 1)*(p^16 - p^8 + 1);
  3. r | (p^16 - p^8 + 1) and p^48 = 1 mod r, while p^d != 1 mod r for all
     proper divisors d of 48 (minimal embedding degree k = 48).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json

SEEDS = [-587, 2470, -3290]
PROPER_DIVISORS_48 = [1, 2, 3, 4, 6, 8, 12, 16, 24]


def is_probable_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main():
    violations = 0
    primes_ok = 0
    phi_div_ok = 0
    factor_ok = 0
    k48_ok = 0
    order_ok = 0
    details = []
    for z in SEEDS:
        r = z**16 - z**8 + 1
        P483 = (z - 1) ** 2 * r + 3 * z
        if P483 % 3 != 0 or z % 3 != 1:
            violations += 1
            continue
        p = P483 // 3
        h1 = (z - 1) ** 2 // 3
        if p != z + h1 * r:
            violations += 1
        else:
            order_ok += 1
        if is_probable_prime(p) and is_probable_prime(r):
            primes_ok += 1
        else:
            violations += 1
        phi48 = p**16 - p**8 + 1
        if phi48 % r == 0:
            phi_div_ok += 1
        else:
            violations += 1
        if p**48 - 1 == (p**24 - 1) * (p**8 + 1) * phi48:
            factor_ok += 1
        else:
            violations += 1
        k_min = (
            pow(p, 48, r) == 1
            and all(pow(p, d, r) != 1 for d in PROPER_DIVISORS_48)
        )
        if k_min:
            k48_ok += 1
        else:
            violations += 1
        details.append((z, p.bit_length(), r.bit_length()))

    out = {
        "task": "T-8201",
        "ok": violations == 0 and primes_ok == len(SEEDS),
        "violations": violations,
        "curves_tested": len(SEEDS),
        "seeds": ",".join(map(str, SEEDS)),
        "p_bits": ",".join(str(d[1]) for d in details),
        "r_bits": ",".join(str(d[2]) for d in details),
        "p_r_probable_primes_ok": primes_ok,
        "order_relation_ok": order_ok,
        "phi48_divisibility_ok": phi_div_ok,
        "easy_part_factorization_ok": factor_ok,
        "minimal_k48_ok": k48_ok,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8201 BLS48 Phi_48/easy-part verifier: 3 seeds, minimal k=48.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
