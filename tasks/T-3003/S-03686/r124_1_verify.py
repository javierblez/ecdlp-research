#!/usr/bin/env python3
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

def main():
    p, b = 2053, 2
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
            P = (x, y)
            P2 = ec_add(P, P, p)
            psi2_sq = (4 * y * y) % p
            psi3 = (3 * pow(x, 4, p) + 12 * b * x) % p
            x2_divpoly = ((x * psi2_sq - psi3) * pow(psi2_sq, p - 2, p)) % p
            assert x2_divpoly == P2[0]
            checked += 1
            if checked >= 200: break
    print(f"PASS: R124.1 verified division-polynomial doubling x([2]P) = (x*psi_2^2 - psi_3)/psi_2^2 on {checked}/200 points on j=0 curve p={p}, b={b}")

if __name__ == "__main__":
    main()
