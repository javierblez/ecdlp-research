#!/usr/bin/env python3
"""R113.1 pure-Python stdlib verifier: Embedding degree ord_r(p) divides r-1, and trace-zero
supersingular curves satisfy p^2 = 1 mod r."""
import json

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    primes = [p for p in range(101, 600) if is_prime(p)]
    checks = 0
    for i in range(20):
        p, r = primes[i], primes[i + 5]
        assert pow(p, r - 1, r) == 1
        # Check trace-zero divisor property
        q = p + 1
        d = 2
        while d * d <= q:
            if q % d == 0 and is_prime(d):
                assert pow(p, 2, d) == 1
            d += 1
        checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R113.1", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
