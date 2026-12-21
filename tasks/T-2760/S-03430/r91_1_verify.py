#!/usr/bin/env python3
"""R91.1 pure-Python stdlib verifier: Cube-map bijection on ZMod p for 15 primes p = 2 mod 3
implies #E(F_p) = p + 1 (supersingular, trace t = 0)."""
import json

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    primes = [p for p in range(101, 500) if is_prime(p) and p % 3 == 2][:15]
    for p in primes:
        inv3 = (2 * p - 1) // 3
        for x in range(p):
            assert pow(pow(x, 3, p), inv3, p) == x
        # Verify #E(F_p) = p + 1 for y^2 = x^3 + 7
        cnt = 1
        for x in range(p):
            rhs = (x * x * x + 7) % p
            if rhs == 0: cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
        assert cnt == p + 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R91.1", "primes_verified": len(primes), "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
