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

def ec_neg(A, p):
    return None if A is None else (A[0], (-A[1]) % p)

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

def main():
    rng = random.Random(20261163)
    curves = discover_j0(10)
    assert len(curves) == 10
    total = 0
    for p, b, r, G in curves:
        for _ in range(10):
            tau = rng.randrange(2, r)
            z = rng.randrange(1, r)
            if z == tau: z = (z + 1) % r
            S0, S1, S2 = G, ec_mul(tau, G, p), ec_mul((tau*tau)%r, G, p)
            a0, a1, a2 = [rng.randrange(1, r) for _ in range(3)]
            b0, b1, b2 = [rng.randrange(1, r) for _ in range(3)]
            rho = rng.randrange(1, r)
            C1 = ec_add(ec_add(ec_mul(a0, S0, p), ec_mul(a1, S1, p), p), ec_mul(a2, S2, p), p)
            C2 = ec_add(ec_add(ec_mul(b0, S0, p), ec_mul(b1, S1, p), p), ec_mul(b2, S2, p), p)
            C_batch = ec_add(C1, ec_mul(rho, C2, p), p)
            y1 = (a0 + a1*z + a2*z*z) % r
            y2 = (b0 + b1*z + b2*z*z) % r
            y_batch = (y1 + rho * y2) % r
            W1 = ec_add(ec_mul((a1 + a2*z)%r, S0, p), ec_mul(a2, S1, p), p)
            W2 = ec_add(ec_mul((b1 + b2*z)%r, S0, p), ec_mul(b2, S1, p), p)
            W_batch = ec_add(W1, ec_mul(rho, W2, p), p)
            lhs = ec_add(C_batch, ec_neg(ec_mul(y_batch, G, p), p), p)
            rhs = ec_mul((tau - z) % r, W_batch, p)
            assert lhs == rhs
            total += 1
    print(f"PASS: R116.3 verified {total}/100 batch-linear KZG commit/open cycles across 10 certified prime-order j=0 curves")

if __name__ == "__main__":
    main()
