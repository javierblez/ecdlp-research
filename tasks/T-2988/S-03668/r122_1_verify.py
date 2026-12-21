#!/usr/bin/env python3
import random

# Verify Semaev f_4 via exact 4x4 Sylvester resultant Res_X(f_3(x1, x2, X), f_3(x3, x4, X)) = 0 (mod p)
# on 4-point zero-sum tuples P1 + P2 + P3 + P4 = O on certified j = 0 curve p = 2053, b = 2, r = 2137!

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

def f3_coeffs_in_X(b, x1, x2, p):
    # f3(x1, x2, X) = A*X^2 + B*X + C
    A = ((x1 - x2) ** 2) % p
    B = (-2 * ((x1 + x2) * x1 * x2 + 2 * b)) % p
    C = ((x1 * x2) ** 2 - 4 * b * (x1 + x2)) % p
    return A, B, C

def sylvester_det_2x2_quads(A1, B1, C1, A2, B2, C2, p):
    # 4x4 Sylvester resultant of A1*X^2 + B1*X + C1 and A2*X^2 + B2*X + C2:
    # Closed-form Res = (A1*C2 - A2*C1)^2 - (A1*B2 - A2*B1)*(B1*C2 - B2*C1)
    return ((A1*C2 - A2*C1)**2 - (A1*B2 - A2*B1)*(B1*C2 - B2*C1)) % p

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
    rng = random.Random(20261221)
    checked = 0
    for _ in range(300):
        k1, k2, k3 = rng.randrange(1, r), rng.randrange(1, r), rng.randrange(1, r)
        k4 = (-k1 - k2 - k3) % r
        if k4 == 0 or len({k1, k2, k3, k4}) < 4 or (k1 + k2) % r == 0: continue
        P1, P2, P3, P4 = [ec_mul(k, G, p) for k in (k1, k2, k3, k4)]
        assert ec_add(ec_add(ec_add(P1, P2, p), P3, p), P4, p) is None
        A1, B1, C1 = f3_coeffs_in_X(b, P1[0], P2[0], p)
        A2, B2, C2 = f3_coeffs_in_X(b, P3[0], P4[0], p)
        res = sylvester_det_2x2_quads(A1, B1, C1, A2, B2, C2, p)
        assert res == 0
        checked += 1
    print(f"PASS: R122.1 verified Semaev f_4 Sylvester resultant Res_X(f_3(x1,x2,X), f_3(x3,x4,X)) = 0 on {checked} 4-point zero-sum tuples on j=0 curve p={p}")

if __name__ == "__main__":
    main()
