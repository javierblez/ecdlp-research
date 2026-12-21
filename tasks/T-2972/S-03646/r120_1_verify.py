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

def velu_3(P, b, p):
    if P is None or P[0] == 0: return None
    x, y = P
    X = ((pow(x, 3, p) + 4 * b) * pow(x * x % p, p - 2, p)) % p
    Y = (y * (pow(x, 3, p) - 8 * b) * pow(pow(x, 3, p), p - 2, p)) % p
    return (X, Y)

def main():
    # Certified j=0 curve with rational 3-torsion (b=1 is a square, so (0,1) has order 3!)
    # p = 2053, b = 1: y^2 = x^3 + 1
    p, b = 2053, 1
    b_prime = (-27 * b) % p
    # Find points on E : y^2 = x^3 + 1
    pts = []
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
            pts.append((x, y))
            if len(pts) >= 200: break
    # Verify 200 images lie on E' : Y^2 = X^3 - 27*b AND homomorphism phi(P+Q) = phi(P) + phi(Q)
    for P in pts:
        Q = velu_3(P, b, p)
        assert (Q[1]**2 - (Q[0]**3 + b_prime)) % p == 0
    rng = random.Random(20261201)
    for _ in range(100):
        P1, P2 = rng.choice(pts), rng.choice(pts)
        S = ec_add(P1, P2, p)
        assert velu_3(S, b, p) == ec_add(velu_3(P1, b, p), velu_3(P2, b, p), p)
    print(f"PASS: R120.1 verified Velu 3-isogeny E(b={b}) -> E'(b'=-27b) on 200 points + 100 homomorphism checks mod p={p}")

if __name__ == "__main__":
    main()
