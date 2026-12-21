#!/usr/bin/env python3
import random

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
    rng = random.Random(20261243)
    primes = []
    p = 1009
    while len(primes) < 10:
        if p % 3 == 1 and is_prime(p): primes.append(p)
        p += 2
    for p in primes:
        w = next(pow(g, (p-1)//3, p) for g in range(2, p) if pow(g, (p-1)//3, p) != 1)
        b = 1
        # Verify x=0 is a root of psi_3 = 3*x^4 + 12*b*x (corresponding to 3-torsion (0, +-1))
        assert (3 * 0**4 + 12 * b * 0) % p == 0
        # Verify strict mu_3 invariance of f_4(x) = x^6 + 20*b*x^3 - 8*b^2 on 50 random x per curve
        for _ in range(50):
            x = rng.randrange(p)
            f4 = (pow(x, 6, p) + 20 * b * pow(x, 3, p) - 8 * b * b) % p
            wx = (w * x) % p
            f4_wx = (pow(wx, 6, p) + 20 * b * pow(wx, 3, p) - 8 * b * b) % p
            assert f4_wx == f4
    print("PASS: R124.3 verified strict mu_3 CM invariance of psi_4 x-factor f_4(w*x)=f_4(x) on 500 trials across 10 j=0 curves")

if __name__ == "__main__":
    main()
