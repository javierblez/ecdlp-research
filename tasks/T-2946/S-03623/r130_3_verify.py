#!/usr/bin/env python3
import hashlib, random

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31):
        if n == q: return True
        if n % q == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11):
        if a >= n: continue
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = (x*x) % n
            if x == n-1: break
        else: return False
    return True

def ec_add(A, B, a, p):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow(2*y1, p-2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p-2, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def ec_mul(k, A, a, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def sqrt_mod(rhs, p):
    if rhs == 0: return 0
    if p % 4 == 3: return pow(rhs, (p+1)//4, p)
    q, s = p-1, 0
    while q%2==0: q//=2; s+=1
    z = 2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    c=pow(z,q,p); t=pow(rhs,q,p); m=s; y=pow(rhs,(q+1)//2,p)
    while t!=1:
        i=1; tmp=(t*t)%p
        while tmp!=1: tmp=(tmp*tmp)%p; i+=1
        bt=pow(c,1<<(m-i-1),p); m=i; c=(bt*bt)%p; t=(t*c)%p; y=(y*bt)%p
    return y

def discover_curves(count=10):
    curves = []; p = 1511
    while len(curves) < count:
        if is_prime(p):
            for a, b in ((1,3),(2,5),(3,7),(1,7),(2,3)):
                if (4*a**3+27*b**2)%p==0: continue
                n = 1 + sum(1 if (x**3+a*x+b)%p==0 else (2 if pow((x**3+a*x+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
                if is_prime(n) and n != p:
                    for x in range(1, p):
                        rhs = (x**3+a*x+b)%p
                        if pow(rhs,(p-1)//2,p)==1:
                            G = (x, sqrt_mod(rhs, p))
                            if ec_mul(n, G, a, p) is None:
                                curves.append((p, a, b, n, G)); break
                    break
        p += 2
    return curves

def main():
    rng = random.Random(20261303)
    curves = discover_curves(10)
    assert len(curves) == 10
    total = 0
    for idx, (p, a, b_c, r, G) in enumerate(curves):
        b_dl = rng.randrange(2, r)
        H = ec_mul(b_dl, G, a, p)
        for trial in range(10):
            x1, x2 = rng.randrange(1, r), rng.randrange(1, r)
            t = rng.randrange(1, r)
            x1p, x2p = (x1 - b_dl * t) % r, (x2 + t) % r
            Y1 = ec_add(ec_mul(x1, G, a, p), ec_mul(x2, H, a, p), a, p)
            Y2 = ec_add(ec_mul(x1p, G, a, p), ec_mul(x2p, H, a, p), a, p)
            assert Y1 == Y2
            # Both witnesses produce valid accepting transcripts for Y1
            for w1, w2 in ((x1, x2), (x1p, x2p)):
                k1, k2 = rng.randrange(1, r), rng.randrange(1, r)
                R = ec_add(ec_mul(k1, G, a, p), ec_mul(k2, H, a, p), a, p)
                c = int.from_bytes(hashlib.sha256(f"WI:{idx}:{trial}:{R}".encode()).digest(), "big") % r
                s1, s2 = (k1 + c * w1) % r, (k2 + c * w2) % r
                assert ec_add(ec_mul(s1, G, a, p), ec_mul(s2, H, a, p), a, p) == ec_add(R, ec_mul(c, Y1, a, p), a, p)
            total += 1
    print(f"PASS: R130.3 verified {total}/100 Okamoto witness-indistinguishable representation pairs across 10 certified prime-order curves")

if __name__ == "__main__":
    main()
