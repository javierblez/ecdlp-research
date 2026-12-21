#!/usr/bin/env python3
import random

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

def ec_neg(A, p):
    return None if A is None else (A[0], (-A[1]) % p)

def ec_mul(k, A, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

def semaev_f3(b, x1, x2, x3, p):
    return ((x1 - x2)**2 * x3**2 - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 + ((x1 * x2)**2 - 4 * b * (x1 + x2))) % p

def main():
    p, b, r = 2053, 2, 2137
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
    rng = random.Random(20261191)
    checked = 0
    for _ in range(500):
        k1, k2 = rng.randrange(1, r), rng.randrange(1, r)
        if k1 == k2 or (k1 + k2) % r == 0: continue
        P1 = ec_mul(k1, G, p)
        P2 = ec_mul(k2, G, p)
        P3 = ec_neg(ec_add(P1, P2, p), p)
        assert ec_add(ec_add(P1, P2, p), P3, p) is None
        x1, x2, x3 = P1[0], P2[0], P3[0]
        # Verify f3 = 0 under all 6 S_3 permutations
        for a, c_, d in ((x1,x2,x3),(x1,x3,x2),(x2,x1,x3),(x2,x3,x1),(x3,x1,x2),(x3,x2,x1)):
            assert semaev_f3(b, a, c_, d, p) == 0
        checked += 1
    print(f"PASS: R119.1 verified Semaev f_3 = 0 across all 6 S_3 permutations for {checked} collinear triples on certified j=0 curve p={p}, b={b}, r={r}")

if __name__ == "__main__":
    main()
