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
    # Find nontrivial cube root of unity w in F_p (p = 1 mod 3)
    w = None
    for g in range(2, p):
        cand = pow(g, (p - 1) // 3, p)
        if cand != 1 and pow(cand, 3, p) == 1:
            w = cand; break
    assert w is not None and pow(w, 3, p) == 1
    # Verify equivariance on 300 random non-root triples AND 200 collinear root triples
    rng = random.Random(20261192)
    for _ in range(300):
        x1, x2, x3 = rng.randrange(p), rng.randrange(p), rng.randrange(p)
        v = semaev_f3(b, x1, x2, x3, p)
        assert semaev_f3(b, (w*x1)%p, (w*x2)%p, (w*x3)%p, p) == (w * v) % p
        assert semaev_f3(b, (w*w*x1)%p, (w*w*x2)%p, (w*w*x3)%p, p) == (w * w * v) % p
    # Find generator for root triples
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
    for _ in range(200):
        k1, k2 = rng.randrange(1, r), rng.randrange(1, r)
        if k1 == k2 or (k1 + k2) % r == 0: continue
        P1, P2 = ec_mul(k1, G, p), ec_mul(k2, G, p)
        P3 = ec_neg(ec_add(P1, P2, p), p)
        x1, x2, x3 = P1[0], P2[0], P3[0]
        assert semaev_f3(b, x1, x2, x3, p) == 0
        assert semaev_f3(b, (w*x1)%p, (w*x2)%p, (w*x3)%p, p) == 0
        assert semaev_f3(b, (w*w*x1)%p, (w*w*x2)%p, (w*w*x3)%p, p) == 0
    print(f"PASS: R119.2 verified mu_3 CM equivariance f_3(w*x) = w*f_3(x) (w={w}) on 300 general triples + 200 root orbits on j=0 curve p={p}, b={b}")

if __name__ == "__main__":
    main()
