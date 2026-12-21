#!/usr/bin/env python3
def main():
    # Complete Twisted Edwards curve over F_p (p = 2053): a = 1 (square), d = 2 (non-square since (2/2053) = -1!)
    p, a, d = 2053, 1, 2
    assert pow(d, (p - 1) // 2, p) == p - 1  # d is non-square -> COMPLETE addition law!
    # Neutral (0, 1)
    assert (a * 0 + 1) % p == (1 + d * 0) % p
    pts = []
    for x in range(p):
        # y^2 * (1 - d*x^2) = 1 - a*x^2
        den = (1 - d * x * x) % p
        num = (1 - a * x * x) % p
        rhs = (num * pow(den, p - 2, p)) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            q, s = p-1, 0
            while q%2==0: q//=2; s+=1
            z = 2
            while pow(z,(p-1)//2,p)!=p-1: z+=1
            c=pow(z,q,p); t=pow(rhs,q,p); m=s; y=pow(rhs,(q+1)//2,p)
            while t!=1:
                i=1; tmp=(t*t)%p
                while tmp!=1: tmp=(tmp*tmp)%p; i+=1
                bt=pow(c,1<<(m-i-1),p); m=i; c=(bt*bt)%p; t=(t*c)%p; y=(y*bt)%p
            # Verify negation (-x, y) is on curve
            nx = (-x) % p
            assert (a * nx * nx + y * y) % p == (1 + d * nx * nx * y * y) % p
            pts.append((x, y))
            if len(pts) >= 200: break
    print(f"PASS: R129.1 verified Twisted Edwards neutral (0,1) & negation (-x,y) on {len(pts)}/200 points (p={p}, a={a}, d={d} non-square)")

if __name__ == "__main__":
    main()
