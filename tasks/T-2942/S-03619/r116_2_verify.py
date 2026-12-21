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
    rng = random.Random(20261162)
    for _ in range(100):
        tau = rng.randrange(2, r)
        z = rng.randrange(1, r)
        if z == tau: z = (z + 1) % r
        S0, S1, S2 = G, ec_mul(tau, G, p), ec_mul((tau*tau) % r, G, p)
        c0, c1, c2 = [rng.randrange(1, r) for _ in range(3)]
        C = ec_add(ec_add(ec_mul(c0, S0, p), ec_mul(c1, S1, p), p), ec_mul(c2, S2, p), p)
        y_val = (c0 + c1*z + c2*z*z) % r
        W = ec_add(ec_mul((c1 + c2*z) % r, S0, p), ec_mul(c2, S1, p), p)
        lhs = ec_add(C, ec_neg(ec_mul(y_val, G, p), p), p)
        rhs = ec_mul((tau - z) % r, W, p)
        assert lhs == rhs
    print(f"PASS: R116.2 verified 100/100 KZG quotient-witness openings on certified j=0 curve p={p}, b={b}, r={r}")

if __name__ == "__main__":
    main()
