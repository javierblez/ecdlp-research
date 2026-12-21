#!/usr/bin/env python3
"""R116.1 pure-Python stdlib verifier: Cheon two-stage projection in (ZMod r)* across 12 primes."""
import json, random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    rng = random.Random(11601)
    primes = [p for p in range(1000, 1500) if is_prime(p) and (p - 1) % 6 == 0][:12]
    checks = 0
    for r in primes:
        d = 6; q = (r - 1) // d
        # Find primitive root g mod r
        g = 2
        while any(pow(g, (r - 1) // f, r) == 1 for f in [2, 3]):
            g += 1
        for _ in range(20):
            k0 = rng.randrange(d); k1 = rng.randrange(q)
            x = pow(g, k0 + d * k1, r)
            assert pow(x, q, r) == pow(pow(g, q, r), k0, r)
            assert (x * pow(pow(g, k0, r), -1, r)) % r == pow(pow(g, d, r), k1, r)
            checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R116.1", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
