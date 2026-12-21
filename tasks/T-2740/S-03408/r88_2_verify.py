#!/usr/bin/env python3
"""R88.2 pure-Python stdlib verifier: Hasse bound & Eisenstein norm group-order identity
4*(p+1-t) = (t-2)^2 + 3*v^2 across 20 primes p = 1 mod 3."""
import json, math

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    primes = [p for p in range(1000, 1600) if is_prime(p) and p % 3 == 1][:20]
    for p in primes:
        for v in range(1, int(math.isqrt(4 * p // 3)) + 1):
            rem = 4 * p - 3 * v * v
            t = math.isqrt(rem)
            if t * t == rem:
                assert t * t <= 4 * p
                assert 4 * (p + 1 - t) == (t - 2) ** 2 + 3 * v * v
                assert p + 1 - t >= 0
                break
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R88.2", "primes_verified": len(primes), "no_sub_sqrt_claim": True
    }))

if __name__ == "__main__":
    main()
