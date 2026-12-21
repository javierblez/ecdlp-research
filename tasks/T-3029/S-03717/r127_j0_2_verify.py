#!/usr/bin/env python3
import random

def main():
    p, b = 2053, 2
    rng = random.Random(20261272)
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
            assert (Y * Y - (pow(X, 3, p) + b * pow(Z, 6, p))) % p == 0
            checked += 1
            if checked >= 200: break
    print(f"PASS: R127.2 verified projective Jacobian scaling equivalence on {checked}/200 points mod p={p}")

if __name__ == "__main__":
    main()
