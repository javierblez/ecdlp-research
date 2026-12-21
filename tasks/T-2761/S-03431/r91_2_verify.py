#!/usr/bin/env python3
"""R91.2 pure-Python stdlib verifier: Primitive cube root of unity minimal polynomial
beta^2 + beta + 1 = 0 across 20 primes p = 1 mod 3."""
import json

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    primes = [p for p in range(101, 500) if is_prime(p) and p % 3 == 1][:20]
    for p in primes:
        for g in range(2, p):
            beta = pow(g, (p - 1) // 3, p)
            if beta != 1:
                assert (beta * beta + beta + 1) % p == 0
                assert pow(beta, 3, p) == 1
                assert ((beta + 1) ** 2) % p == beta
                break
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R91.2", "primes_verified": len(primes), "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
