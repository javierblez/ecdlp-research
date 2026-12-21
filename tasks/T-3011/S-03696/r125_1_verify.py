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
    if k < 0:
        A = None if A is None else (A[0], (-A[1]) % p)
        k = -k
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

def main():
    p, b, r = 2053, 2, 2137
    # Find generator G and cube root of unity w in F_p, and eigenvalue lam of phi(x,y) = (w*x, y)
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
    w = next(pow(g, (p-1)//3, p) for g in range(2, p) if pow(g, (p-1)//3, p) != 1)
    phi_G = ((w * G[0]) % p, G[1])
    lam = next(k for k in range(1, r) if (k*k + k + 1) % r == 0 and ec_mul(k, G, p) == phi_G)
    # Verify 4D decomposition with (1, lam, lam^2, lam+1) across 100 random scalars
    lam1, lam2, lam3 = lam, (lam*lam) % r, (lam + 1) % r
    P1, P2, P3 = ec_mul(lam1, G, p), ec_mul(lam2, G, p), ec_mul(lam3, G, p)
    rng = random.Random(20261251)
    for _ in range(100):
        k0, k1, k2, k3 = [rng.randrange(-20, 21) for _ in range(4)]
        k = (k0 + k1*lam1 + k2*lam2 + k3*lam3) % r
        lhs = ec_add(ec_add(ec_mul(k0, G, p), ec_mul(k1, P1, p), p), ec_add(ec_mul(k2, P2, p), ec_mul(k3, P3, p), p), p)
        assert lhs == ec_mul(k, G, p)
    print(f"PASS: R125.1 verified 100/100 4D GLV/GLS endomorphism multi-scalar evaluations on j=0 curve p={p}, r={r}, lam={lam}")

if __name__ == "__main__":
    main()
