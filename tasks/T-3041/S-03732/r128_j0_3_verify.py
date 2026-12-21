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

def mont_add_aff(P, Q, A, B, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3*x1*x1 + 2*A*x1 + 1) * pow((2*B*y1) % p, p-2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p-2, p)) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def mont_mul_aff(k, P, A, B, p):
    R = None; Q = P
    while k > 0:
        if k & 1: R = mont_add_aff(R, Q, A, B, p)
        Q = mont_add_aff(Q, Q, A, B, p)
        k >>= 1
    return R

def xDBL(X, Z, a24, p):
    v1 = (X + Z) % p; v1 = (v1 * v1) % p
    v2 = (X - Z) % p; v2 = (v2 * v2) % p
    X2 = (v1 * v2) % p
    v3 = (v1 - v2) % p
    Z2 = (v3 * (v2 + a24 * v3)) % p
    return X2, Z2

def xADD(X1, Z1, X2, Z2, Xd, Zd, p):
    v0 = (X1 + Z1) % p; v1 = (X2 - Z2) % p; v1 = (v1 * v0) % p
    v0 = (X1 - Z1) % p; v2 = (X2 + Z2) % p; v2 = (v2 * v0) % p
    X3 = (Zd * pow(v1 + v2, 2, p)) % p
    Z3 = (Xd * pow(v1 - v2, 2, p)) % p
    return X3, Z3

def mont_ladder_x(k, xP, A, p):
    a24 = ((A + 2) * pow(4, p - 2, p)) % p
    X0, Z0 = 1, 0
    X1, Z1 = xP, 1
    for bit in bin(k)[2:]:
        if bit == '0':
            X1, Z1 = xADD(X0, Z0, X1, Z1, xP, 1, p)
            X0, Z0 = xDBL(X0, Z0, a24, p)
        else:
            X0, Z0 = xADD(X0, Z0, X1, Z1, xP, 1, p)
            X1, Z1 = xDBL(X1, Z1, a24, p)
    return None if Z0 == 0 else (X0 * pow(Z0, p - 2, p)) % p

def main():
    rng = random.Random(20261283)
    primes = []
    p = 1009
    while len(primes) < 10:
        if is_prime(p): primes.append(p)
        p += 2
    total = 0
    for p in primes:
        A, B = 6, 1
        # Find a point on y^2 = x^3 + 6*x^2 + x mod p
        P = None
        for x in range(2, p):
            rhs = (x**3 + A*x*x + x) % p
            if pow(rhs, (p-1)//2, p) == 1:
                y = next(y for y in range(1, p) if (y*y)%p == rhs)
                P = (x, y); break
        for _ in range(10):
            k = rng.randrange(2, 200)
            aff = mont_mul_aff(k, P, A, B, p)
            lx = mont_ladder_x(k, P[0], A, p)
            if aff is None: assert lx is None
            else: assert lx == aff[0]
            total += 1
    print(f"PASS: R128.3 verified x-only Montgomery ladder == affine scalar mul on {total}/100 trials across 10 Montgomery curves")

if __name__ == "__main__":
    main()
