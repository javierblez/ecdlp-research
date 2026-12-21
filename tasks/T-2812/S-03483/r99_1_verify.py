#!/usr/bin/env python3
"""R99.1 pure-Python stdlib verifier: Quadratic-twist order sum #E + #E' = 2(p+1)."""
import json

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def count_j0(b, p):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

def main():
    primes = [p for p in range(101, 400) if is_prime(p) and p % 3 == 1][:15]
    for p in primes:
        # Pick non-square d mod p; quadratic twist of y^2 = x^3 + b is y^2 = x^3 + b*d^3
        d = next(z for z in range(2, p) if pow(z, (p - 1) // 2, p) == p - 1)
        b = 7
        n1 = count_j0(b, p)
        n2 = count_j0((b * pow(d, 3, p)) % p, p)
        assert n1 + n2 == 2 * (p + 1)
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R99.1", "primes_verified": len(primes), "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
