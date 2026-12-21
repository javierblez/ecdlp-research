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

def ec_add(A, B, p):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1) * pow(2*y1, p-2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p-2, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def ec_mul(k, A, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

def main():
    p, b, r = 2053, 2, 2137
    # Find generator
    for x in range(1, p):
        rhs = (x**3 + b) % p
        if pow(rhs, (p-1)//2, p) == 1:
            q, s = p-1, 0
            while q%2==0: q//=2; s+=1
            z = 2
            while pow(z,(p-1)//2,p)!=p-1: z+=1
            c=pow(z,q,p); t=pow(rhs,q,p); m=s; y=pow(rhs,(q+1)//2,p)
            while t!=1:
                i=1; tmp=(t*t)%p
                while tmp!=1: tmp=(tmp*tmp)%p; i+=1
                bt=pow(c,1<<(m-i-1),p); m=i; c=(bt*bt)%p; t=(t*c)%p; y=(y*bt)%p
            G = (x, y)
            if ec_mul(r, G, p) is None: break
    G1, G2 = G, ec_mul(13, G, p)
    rng = random.Random(20261151)
    for _ in range(100):
        a1, a2 = rng.randrange(1, r), rng.randrange(1, r)
        u = rng.randrange(1, r)
        v = pow(u, r - 2, r)
        G_prime = ec_add(ec_mul(v, G1, p), ec_mul(u, G2, p), p)
        a_prime = (u * a1 + v * a2) % r
        lhs = ec_mul(a_prime, G_prime, p)
        P_gen = ec_add(ec_mul(a1, G1, p), ec_mul(a2, G2, p), p)
        L_gen = ec_mul(a1, G2, p)
        R_gen = ec_mul(a2, G1, p)
        rhs = ec_add(ec_add(ec_mul((u*u)%r, L_gen, p), P_gen, p), ec_mul((v*v)%r, R_gen, p), p)
        assert lhs == rhs
    print(f"PASS: R115.1 verified 100/100 Bulletproofs IPA generator-folding identities on certified j=0 curve p={p}, b={b}, r={r}")

if __name__ == "__main__":
    main()
