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

def jac_dbl(X, Y, Z, p):
    M = (3 * X * X) % p
    Y2 = (Y * Y) % p
    S = (4 * X * Y2) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    Z3 = (2 * Y * Z) % p
    return X3, Y3, Z3

def sqrt_mod(rhs, p):
    if rhs == 0: return 0
    if p % 4 == 3: return pow(rhs, (p+1)//4, p)
    q, s = p-1, 0
    while q%2==0: q//=2; s+=1
    z = 2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    c=pow(z,q,p); t=pow(rhs,q,p); m=s; y=pow(rhs,(q+1)//2,p)
    while t!=1:
        i=1; tmp=(t*t)%p
        while tmp!=1: tmp=(tmp*tmp)%p; i+=1
        bt=pow(c,1<<(m-i-1),p); m=i; c=(bt*bt)%p; t=(t*c)%p; y=(y*bt)%p
    return y

def main():
    rng = random.Random(20261273)
    primes = []
    p = 1009
    while len(primes) < 10:
        if p % 3 == 1 and is_prime(p): primes.append(p)
        p += 2
    total = 0
    for p in primes:
        b = 2
        w = next(pow(g, (p-1)//3, p) for g in range(2, p) if pow(g, (p-1)//3, p) != 1)
        cnt = 0
        for x in range(1, p):
            rhs = (x**3 + b) % p
            if pow(rhs, (p-1)//2, p) == 1:
                y = sqrt_mod(rhs, p)
                lam = rng.randrange(1, p)
                X, Y, Z = (x*lam*lam)%p, (y*pow(lam,3,p))%p, lam
                wX = (w * X) % p
                assert (Y*Y - (pow(wX,3,p) + b*pow(Z,6,p))) % p == 0
                # Commutation with Jacobian doubling: [2]([w]P) = [w]([2]P)
                X2, Y2, Z2 = jac_dbl(X, Y, Z, p)
                wX2, wY2, wZ2 = jac_dbl(wX, Y, Z, p)
                assert wX2 == (w * X2) % p and wY2 == Y2 and wZ2 == Z2
                cnt += 1; total += 1
                if cnt >= 20: break
    assert total == 200
    print(f"PASS: R127.3 verified inversion-free Jacobian CM action & doubling commutation on {total}/200 points across 10 j=0 curves")

if __name__ == "__main__":
    main()
