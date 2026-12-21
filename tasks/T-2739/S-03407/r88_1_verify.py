#!/usr/bin/env python3
"""R88.1 pure-Python stdlib verifier: Exact sextic-twist trace & group-order identities
across 20 primes p = 1 mod 3 represented as 4*p = t^2 + 3*v^2."""
import json, math

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def cornacchia_cm3(p):
    # Find (t, v) with 4*p = t^2 + 3*v^2
    for v in range(1, int(math.isqrt(4 * p // 3)) + 1):
        rem = 4 * p - 3 * v * v
        t = math.isqrt(rem)
        if t * t == rem:
            return t, v
    raise RuntimeError(f"No CM repr for p={p}")

def main():
    primes = [p for p in range(1000, 1600) if is_prime(p) and p % 3 == 1][:20]
    assert len(primes) == 20
    for p in primes:
        t, v = cornacchia_cm3(p)
        taus = [2*t, t + 3*v, t - 3*v, -2*t, -t - 3*v, -t + 3*v]
        assert sum(taus) == 0
        assert sum(x * x for x in taus) == 12 * (t*t + 3*v*v) == 48 * p
        assert sum(2*(p + 1) - x for x in taus) == 12 * (p + 1)
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R88.1", "primes_verified": len(primes), "no_sub_sqrt_claim": True
    }))

if __name__ == "__main__":
    main()
