#!/usr/bin/env python3
import hashlib, random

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
    rng = random.Random(20261172)
    for t in range(100):
        s_scan, b_spend, r_eph = rng.randrange(1, r), rng.randrange(1, r), rng.randrange(1, r)
        S, B, R = ec_mul(s_scan, G, p), ec_mul(b_spend, G, p), ec_mul(r_eph, G, p)
        sh_sender = ec_mul(r_eph, S, p)
        sh_recip = ec_mul(s_scan, R, p)
        assert sh_sender == sh_recip
        h = int.from_bytes(hashlib.sha256(f"EIP5564:{t}:{sh_sender}".encode()).digest(), "big") % r
        P_stealth = ec_add(B, ec_mul(h, G, p), p)
        p_priv = (b_spend + h) % r
        assert ec_mul(p_priv, G, p) == P_stealth
    print(f"PASS: R117.2 verified 100/100 EIP-5564 dual-key stealth derivations on certified j=0 curve p={p}, b={b}, r={r}")

if __name__ == "__main__":
    main()
