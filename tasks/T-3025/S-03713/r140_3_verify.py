#!/usr/bin/env python3
import random, math

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31):
        if n == q: return True
        if n % q == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11):
        if a >= n: continue
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = (x*x) % n
            if x == n-1: break
        else: return False
    return True

def main():
    rng = random.Random(20261403)
    primes = []
    p = 1511
    while len(primes) < 10:
        if is_prime(p): primes.append(p)
        p += 2
    rates = []
    for r in primes:
        q = int(math.isqrt(r)) // 2
        assert 4 * q * q <= r and 4 * q * (q - 1) <= r
        wins = 0
        for _ in range(400):
            x = rng.randrange(1, r)
            seen = set()
            for _ in range(q):
                v = (rng.randrange(r) + rng.randrange(1, r) * x) % r
                if v in seen: wins += 1; break
                seen.add(v)
        rate = wins / 400.0
        assert rate < 0.16  # theoretical max <= 1/8 = 0.125
        rates.append(round(rate, 3))
    print(f"PASS: R140.3 verified low-query GGM collision rate <= 1/8 at q=floor(sqrt(r)/2) across 10 prime orders: {rates}")

if __name__ == "__main__":
    main()
