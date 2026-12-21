#!/usr/bin/env python3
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

def count_j0(p, b):
    return 1 + sum(1 if (x**3+b)%p==0 else (2 if pow((x**3+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))

def main():
    # Verify quadratic-twist duality N + N_tw = 2p + 2 and N*N_tw = (p+1)^2 - t^2 across 10 primes p = 1 mod 3
    primes = []
    p = 1009
    while len(primes) < 10:
        if p % 3 == 1 and is_prime(p): primes.append(p)
        p += 2
    for p in primes:
        # Find quadratic non-residue d mod p -> quadratic twist of y^2 = x^3 + 1 is y^2 = x^3 + d^3
        d = next(g for g in range(2, p) if pow(g, (p - 1) // 2, p) == p - 1)
        N = count_j0(p, 1)
        N_tw = count_j0(p, pow(d, 3, p))
        t = p + 1 - N
        assert N + N_tw == 2 * p + 2
        assert N * N_tw == (p + 1) ** 2 - t * t
        assert t * t <= 4 * p
    print("PASS: R123.1 verified quadratic-twist order duality N + N_tw = 2p + 2 & Hasse bound t^2 <= 4p across 10 j=0 curves")

if __name__ == "__main__":
    main()
