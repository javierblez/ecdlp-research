#!/usr/bin/env python3
"""R92.1 pure-Python stdlib verifier: Exact a=0 affine doubling soundness on 10 j=0 curves."""
import json

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    primes = [p for p in range(101, 400) if is_prime(p) and p % 3 == 1][:10]
    checks = 0
    for p in primes:
        b = 7
        for x in range(1, p):
            rhs = (x**3 + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                for y in range(1, p):
                    if (y * y) % p == rhs:
                        lam = (3 * x * x) * pow(2 * y, -1, p) % p
                        x3 = (lam * lam - 2 * x) % p
                        y3 = (lam * (x - x3) - y) % p
                        assert (y3 * y3) % p == (x3**3 + b) % p
                        checks += 1
                        break
                if checks % 20 == 0:
                    break
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R92.1", "doublings_verified": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
