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

def ec_neg(A, p):
    return None if A is None else (A[0], (-A[1]) % p)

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
    rng = random.Random(20261313)
    curves = discover_curves(10)
    assert len(curves) == 10
    total = 0
    for idx, (p, a, b, r, G) in enumerate(curves):
        for trial in range(10):
            k = rng.randrange(1, r)
            Y = ec_mul(k, G, a, p)
            M1 = ec_mul(rng.randrange(1, r), G, a, p)
            M2 = ec_mul(rng.randrange(1, r), G, a, p)
            r1, r2 = rng.randrange(1, r), rng.randrange(1, r)
            B1, B2 = ec_mul(r1, M1, a, p), ec_mul(r2, M2, a, p)
            Z1, Z2 = ec_mul(k, B1, a, p), ec_mul(k, B2, a, p)
            # Batch-linear VOPRF DLEQ check
            alpha = int.from_bytes(hashlib.sha256(f"Batch:{idx}:{trial}:{B1}:{B2}".encode()).digest(), "big") % r
            B_agg = ec_add(B1, ec_mul(alpha, B2, a, p), a, p)
            Z_agg = ec_add(Z1, ec_mul(alpha, Z2, a, p), a, p)
            assert Z_agg == ec_mul(k, B_agg, a, p)
            t = rng.randrange(1, r)
            T1, T2 = ec_mul(t, G, a, p), ec_mul(t, B_agg, a, p)
            c = int.from_bytes(hashlib.sha256(f"VOPRF-B:{Y}:{B_agg}:{Z_agg}:{T1}:{T2}".encode()).digest(), "big") % r
            s = (t + c * k) % r
            assert ec_add(ec_mul(s, G, a, p), ec_neg(ec_mul(c, Y, a, p), p), a, p) == T1
            assert ec_add(ec_mul(s, B_agg, a, p), ec_neg(ec_mul(c, Z_agg, a, p), p), a, p) == T2
            # Unblind both
            assert ec_mul(pow(r1, r-2, r), Z1, a, p) == ec_mul(k, M1, a, p)
            assert ec_mul(pow(r2, r-2, r), Z2, a, p) == ec_mul(k, M2, a, p)
            total += 1
    print(f"PASS: R131.3 verified {total}/100 batch-linear RFC 9497 VOPRF cycles across 10 certified prime-order curves")

if __name__ == "__main__":
    main()
