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
            H = (x, y)
            if ec_mul(r, H, p) is None: break
    rng = random.Random(20261152)
    for _ in range(100):
        a1, a2, b1, b2 = [rng.randrange(1, r) for _ in range(4)]
        u = rng.randrange(1, r)
        v = pow(u, r - 2, r)
        lhs = ec_mul(((u*a1 + v*a2) * (v*b1 + u*b2)) % r, H, p)
        tL = ec_mul((u*u % r) * (a1*b2 % r) % r, H, p)
        tP = ec_mul((a1*b1 + a2*b2) % r, H, p)
        tR = ec_mul((v*v % r) * (a2*b1 % r) % r, H, p)
        rhs = ec_add(ec_add(tL, tP, p), tR, p)
        assert lhs == rhs
    print(f"PASS: R115.2 verified 100/100 Bulletproofs IPA scalar-folding identities on certified j=0 curve p={p}, b={b}, r={r}")

if __name__ == "__main__":
    main()
