#!/usr/bin/env python3
"""R99.2 pure-Python stdlib verifier: G_3 orbit x-sum = 0 and x-product = x^3."""
import json

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    primes = [p for p in range(101, 500) if is_prime(p) and p % 3 == 1][:15]
    for p in primes:
        beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        for x in range(1, 20):
            assert (x + beta * x + beta * beta * x) % p == 0
            assert (x * (beta * x) * (beta * beta * x)) % p == pow(x, 3, p)
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R99.2", "primes_verified": len(primes), "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
