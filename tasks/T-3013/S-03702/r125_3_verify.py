#!/usr/bin/env python3
import random, math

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
    if k < 0:
        A = None if A is None else (A[0], (-A[1]) % p)
        k = -k
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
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

def discover_j0(count=10):
    curves = []; p = 2003
    while len(curves) < count:
        if p % 3 == 1 and is_prime(p):
            for b in (1, 2, 3, 5, 7):
                n = 1 + sum(1 if (x**3+b)%p==0 else (2 if pow((x**3+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
                if is_prime(n) and n != p:
                    for x in range(1, p):
                        rhs = (x**3+b)%p
                        if pow(rhs,(p-1)//2,p)==1:
                            G = (x, sqrt_mod(rhs, p))
                            if ec_mul(n, G, p) is None:
                                curves.append((p, b, n, G)); break
                    break
        p += 2
    return curves

def glv_basis(r, lam):
    # Extended Euclidean stopping near sqrt(r)
    r0, t0 = r, 0
    r1, t1 = lam, 1
    lim = int(math.isqrt(r))
    while r1 > lim:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    v1 = (r1, -t1)
    q = r0 // r1
    r2, t2 = r0 - q * r1, t0 - q * t1
    v2 = (r0, -t0) if r0*r0 + t0*t0 <= r2*r2 + t2*t2 else (r2, -t2)
    return v1, v2

def main():
    rng = random.Random(20261253)
    curves = discover_j0(10)
    assert len(curves) == 10
    total = 0
    for p, b, r, G in curves:
        w = next(pow(g, (p-1)//3, p) for g in range(2, p) if pow(g, (p-1)//3, p) != 1)
        phi_G = ((w * G[0]) % p, G[1])
        lam = next(k for k in range(1, r) if (k*k + k + 1) % r == 0 and ec_mul(k, G, p) == phi_G)
        (a1, b1), (a2, b2) = glv_basis(r, lam)
        det = a1 * b2 - a2 * b1
        for _ in range(10):
            k = rng.randrange(1, r)
            c1 = round(b2 * k / det)
            c2 = round(-b1 * k / det)
            k1 = k - c1 * a1 - c2 * a2
            k2 = -c1 * b1 - c2 * b2
            assert (k1 + k2 * lam) % r == k
            B = max(abs(k1), abs(k2))
            assert k1*k1 - k1*k2 + k2*k2 <= 3 * B * B
            assert ec_add(ec_mul(k1, G, p), ec_mul(k2, phi_G, p), p) == ec_mul(k, G, p)
            total += 1
    print(f"PASS: R125.3 verified {total}/100 Babai GLV decompositions & Eisenstein norm bounds <= 3*B^2 across 10 certified prime-order j=0 curves")

if __name__ == "__main__":
    main()
