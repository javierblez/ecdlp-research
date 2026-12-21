#!/usr/bin/env python3
import random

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

def f3_coeffs(b, x1, x2, p):
    return ((x1 - x2)**2) % p, (-2*((x1+x2)*x1*x2 + 2*b)) % p, ((x1*x2)**2 - 4*b*(x1+x2)) % p

def res_f4(b, x1, x2, x3, x4, p):
    A1, B1, C1 = f3_coeffs(b, x1, x2, p)
    A2, B2, C2 = f3_coeffs(b, x3, x4, p)
    return ((A1*C2 - A2*C1)**2 - (A1*B2 - A2*B1)*(B1*C2 - B2*C1)) % p

def main():
    rng = random.Random(20261223)
    curves = discover_j0(10)
    assert len(curves) == 10
    total = 0
    for p, b, r, G in curves:
        w = next(pow(g, (p-1)//3, p) for g in range(2, p) if pow(g, (p-1)//3, p) != 1)
        for _ in range(20):
            k1, k2, k3 = rng.randrange(1, r), rng.randrange(1, r), rng.randrange(1, r)
            k4 = (-k1 - k2 - k3) % r
            if k4 == 0 or len({k1, k2, k3, k4}) < 4 or (k1 + k2) % r == 0: continue
            xs = [ec_mul(k, G, p)[0] for k in (k1, k2, k3, k4)]
            assert res_f4(b, *xs, p) == 0
            assert res_f4(b, *[(w*x)%p for x in xs], p) == 0
            assert res_f4(b, *[(w*w*x)%p for x in xs], p) == 0
            total += 1
    print(f"PASS: R122.3 verified Semaev f_4 Sylvester resultant vanishing & mu_3 CM invariance on {total} 4-point zero-sum orbits across 10 certified j=0 curves")

if __name__ == "__main__":
    main()
