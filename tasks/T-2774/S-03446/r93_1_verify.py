#!/usr/bin/env python3
"""R93.1 pure-Python stdlib verifier: Exact 6-point G_6 orbit distinctness across 15 primes p = 1 mod 3."""
import json

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    primes = [p for p in range(101, 500) if is_prime(p) and p % 3 == 1][:15]
    checks = 0
    for p in primes:
        beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        for x in range(1, 30):
            rhs = (x**3 + 7) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                y = next(yy for yy in range(1, p) if (yy * yy) % p == rhs)
                orb = {
                    (x, y), ((beta * x) % p, y), ((beta * beta * x) % p, y),
                    (x, (-y) % p), ((beta * x) % p, (-y) % p), ((beta * beta * x) % p, (-y) % p),
                }
                assert len(orb) == 6
                checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R93.1", "orbits_verified": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
