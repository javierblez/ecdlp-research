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

def dot(u, v): return sum(a * b for a, b in zip(u, v))

def gs(B):
    n = len(B); Bstar = []; mu = [[0.0]*n for _ in range(n)]; norm2 = [0.0]*n
    for i in range(n):
        v = [float(x) for x in B[i]]
        for j in range(i):
            if norm2[j] > 0:
                mu[i][j] = dot(B[i], Bstar[j]) / norm2[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(len(v))]
        Bstar.append(v); norm2[i] = dot(v, v)
    return Bstar, mu, norm2

def lll(basis, delta=0.99):
    B = [list(row) for row in basis]; n = len(B); Bstar, mu, norm2 = gs(B); k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = round(mu[k][j])
                B[k] = [B[k][i] - q * B[j][i] for i in range(len(B[k]))]
                Bstar, mu, norm2 = gs(B)
        if norm2[k] >= (delta - mu[k][k - 1] ** 2) * norm2[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, norm2 = gs(B)
            k = max(k - 1, 1)
    return B

def main():
    rng = random.Random(20261333)
    curves = discover_curves(10)
    assert len(curves) == 10
    recovered = 0
    for idx, (p, a, b_c, q, G) in enumerate(curves):
        sk = rng.randrange(1, q)
        Q = ec_mul(sk, G, a, p)
        # Generate m=8 biased-nonce real ECDSA signatures with k < q // 16 (4 MSBs zero)
        B_bound = max(4, q // 16)
        ts, us = [], []
        while len(ts) < 8:
            k = rng.randrange(1, B_bound)
            R = ec_mul(k, G, a, p)
            r_sig = R[0] % q
            if r_sig == 0: continue
            z = rng.randrange(1, q)
            s_sig = (pow(k, q - 2, q) * (z + r_sig * sk)) % q
            if s_sig == 0: continue
            s_inv = pow(s_sig, q - 2, q)
            t_i = (r_sig * s_inv) % q
            u_i = (z * s_inv) % q
            assert (t_i * sk + u_i) % q == k
            ts.append(t_i); us.append(u_i)
        m = len(ts); dim = m + 2
        basis = []
        for i in range(m):
            row = [0]*dim; row[i] = q * q; basis.append(row)
        basis.append([q * t for t in ts] + [B_bound, 0])
        basis.append([q * u for u in us] + [0, q * B_bound])
        red = lll(basis)
        found = False
        for v in red:
            if abs(v[-1]) == q * B_bound:
                sgn = 1 if v[-1] == q * B_bound else -1
                cand = (sgn * v[-2] // B_bound) % q
                if ec_mul(cand, G, a, p) == Q:
                    assert cand == sk
                    found = True; break
        if found: recovered += 1
    assert recovered == 10, f"Expected 10/10 ECDSA LLL key recoveries, got {recovered}"
    print(f"PASS: R133.3 recovered {recovered}/10 full ECDLP secret keys from biased-nonce ECDSA via pure-Python LLL across 10 certified prime-order curves")

if __name__ == "__main__":
    main()
