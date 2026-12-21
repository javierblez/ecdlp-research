#!/usr/bin/env python3
def main():
    # Montgomery curve y^2 = x^3 + 6*x^2 + x mod p = 2053 (B = 1, A = 6)
    p, A, B = 2053, 6, 1
    checked = 0
    for x in range(1, p):
        rhs = (x**3 + A*x*x + x) % p
        if rhs == 0: continue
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
            # Standard tangent doubling
            lam = ((3*x*x + 2*A*x + 1) * pow((2*B*y)%p, p-2, p)) % p
            x2_tan = (B * lam * lam - A - 2*x) % p
            # Montgomery x-only doubling
            x2_mont = (pow(x*x - 1, 2, p) * pow((4*x*(x*x + A*x + 1)) % p, p-2, p)) % p
            assert x2_tan == x2_mont
            checked += 1
            if checked >= 200: break
    print(f"PASS: R128.1 verified Montgomery x-only doubling == affine tangent doubling on {checked}/200 points mod p={p}")

if __name__ == "__main__":
    main()
