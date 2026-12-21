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

def factorize(n):
    facs = {}; d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: facs[n] = facs.get(n, 0) + 1
    return facs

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

def ec_neg(A, p): return None if A is None else (A[0], (-A[1]) % p)

def ec_mul(k, A, a, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def dlog_small(G, Q, r, a, p):
    cur = None
    for d in range(r):
        if cur == Q: return d
        cur = ec_add(cur, G, a, p)
    raise RuntimeError("dlog failed")

def pohlig_hellman_full(G, Q, ord_G, a, p):
    facs = factorize(ord_G)
    x_crt, mod_crt = 0, 1
    for q, e in facs.items():
        qe = q ** e
        G_sub = ec_mul(ord_G // qe, G, a, p)
        Q_sub = ec_mul(ord_G // qe, Q, a, p)
        gamma = ec_mul(q ** (e - 1), G_sub, a, p)
        xk = 0
        for k in range(e):
            Hk = ec_mul(q ** (e - 1 - k), ec_add(Q_sub, ec_neg(ec_mul(xk, G_sub, a, p), p), a, p), a, p)
            dk = dlog_small(gamma, Hk, q, a, p)
            xk += dk * (q ** k)
        # CRT combine (x_crt mod mod_crt) and (xk mod qe)
        inv = pow(mod_crt, -1, qe)
        x_crt = x_crt + mod_crt * (((xk - x_crt) * inv) % qe)
        mod_crt *= qe
    return x_crt % ord_G

def main():
    rng = random.Random(20261423)
    broken = 0
    p = 503
    while broken < 10:
        if is_prime(p):
            for a, b in ((1, 1), (2, 3), (3, 5)):
                if (4*a**3 + 27*b**2) % p == 0: continue
                n = 1 + sum(1 if (x**3+a*x+b)%p==0 else (2 if pow((x**3+a*x+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
                facs = factorize(n)
                if len(facs) >= 2 and max(facs) <= 47:
                    # Find point of large smooth order
                    for x in range(1, p):
                        rhs = (x**3 + a*x + b) % p
                        if pow(rhs, (p-1)//2, p) == 1:
                            y = next(y for y in range(1, p) if (y*y)%p == rhs)
                            G = (x, y)
                            # Compute exact order of G
                            ord_G = n
                            for q in facs:
                                while ord_G % q == 0 and ec_mul(ord_G // q, G, a, p) is None:
                                    ord_G //= q
                            if len(factorize(ord_G)) >= 2:
                                for _ in range(3):
                                    sk = rng.randrange(1, ord_G)
                                    Q = ec_mul(sk, G, a, p)
                                    assert pohlig_hellman_full(G, Q, ord_G, a, p) == sk
                                broken += 1; break
                    break
        p += 2
    print(f"PASS: R142.3 broke {broken}/10 composite-order elliptic curves (30/30 instances) via full Pohlig-Hellman + CRT")

if __name__ == "__main__":
    main()
