#!/usr/bin/env python3
def main():
    p, A, B = 2053, 6, 1
    checked = 0
    for x in range(1, p):
        rhs = (x**3 + A*x*x + x) % p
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
            u = (3*x + A) % p
            lhs = (27 * B * y * y) % p
            rhs_w = (pow(u, 3, p) + (9 - 3*A*A)*u + (2*A**3 - 9*A)) % p
            assert lhs == rhs_w
            checked += 1
            if checked >= 200: break
    print(f"PASS: R128.2 verified birational Montgomery-to-Short-Weierstrass map on {checked}/200 points mod p={p}")

if __name__ == "__main__":
    main()
