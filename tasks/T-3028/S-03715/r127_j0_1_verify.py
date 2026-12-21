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

def jac_dbl(X, Y, Z, p):
    M = (3 * X * X) % p
    Y2 = (Y * Y) % p
    S = (4 * X * Y2) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    Z3 = (2 * Y * Z) % p
    return X3, Y3, Z3

def main():
    p, b = 2053, 2
    rng = random.Random(20261271)
    checked = 0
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
            lam = rng.randrange(1, p)
            X, Y, Z = (x * lam * lam) % p, (y * pow(lam, 3, p)) % p, lam
            X3, Y3, Z3 = jac_dbl(X, Y, Z, p)
            assert (Y3 * Y3 - (pow(X3, 3, p) + b * pow(Z3, 6, p))) % p == 0
            # Convert back to affine and compare with affine doubling
            iz2 = pow((Z3 * Z3) % p, p - 2, p)
            iz3 = pow(pow(Z3, 3, p), p - 2, p)
            aff_jac = ((X3 * iz2) % p, (Y3 * iz3) % p)
            assert aff_jac == ec_add((x, y), (x, y), p)
            checked += 1
            if checked >= 200: break
    print(f"PASS: R127.1 verified inversion-free Jacobian doubling curve closure & affine equivalence on {checked}/200 points mod p={p}")

if __name__ == "__main__":
    main()
