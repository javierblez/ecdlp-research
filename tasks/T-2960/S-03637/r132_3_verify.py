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
    rng = random.Random(20261323)
    curves = discover_curves(10)
    assert len(curves) == 10
    total = 0
    for idx, (p, a, b_c, r, G) in enumerate(curves):
        for trial in range(10):
            sa, sb = rng.randrange(1, r), rng.randrange(1, r)
            xa, yb = rng.randrange(1, r), rng.randrange(1, r)
            A, B = ec_mul(sa, G, a, p), ec_mul(sb, G, a, p)
            X, Y = ec_mul(xa, G, a, p), ec_mul(yb, G, a, p)
            d = int.from_bytes(hashlib.sha256(f"HMQV-d:{idx}:{trial}:{X}:{B}".encode()).digest(), "big") % r
            e = int.from_bytes(hashlib.sha256(f"HMQV-e:{idx}:{trial}:{Y}:{A}".encode()).digest(), "big") % r
            sig_A = ec_mul((xa + d * sa) % r, ec_add(Y, ec_mul(e, B, a, p), a, p), a, p)
            sig_B = ec_mul((yb + e * sb) % r, ec_add(X, ec_mul(d, A, a, p), a, p), a, p)
            assert sig_A == sig_B
            total += 1
    print(f"PASS: R132.3 verified {total}/100 end-to-end HMQV authenticated key exchanges across 10 certified prime-order curves")

if __name__ == "__main__":
    main()
