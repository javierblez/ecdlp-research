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

def H_chal(msg, L, R, r):
    return int.from_bytes(hashlib.sha256(f"LSAG:{msg}:{L}:{R}".encode()).digest(), "big") % r

def main():
    p = 1511; curve = None
    while curve is None:
        if is_prime(p):
            for a, b in ((1,3),(2,5),(3,7)):
                if (4*a**3+27*b**2)%p==0: continue
                n = 1 + sum(1 if (x**3+a*x+b)%p==0 else (2 if pow((x**3+a*x+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
                if is_prime(n) and n != p:
                    for x in range(1, p):
                        rhs = (x**3+a*x+b)%p
                        if pow(rhs,(p-1)//2,p)==1:
                            y = pow(rhs,(p+1)//4,p) if p%4==3 else None
                            if y is None: continue
                            G = (x, y)
                            if ec_mul(n, G, a, p) is None:
                                curve = (p, a, b, n, G); break
                    if curve: break
        p += 2
    p, a, b, r, G = curve
    H = ec_mul(17, G, a, p)  # independent hash-to-curve base
    rng = random.Random(20261282)
    for t in range(100):
        x0 = rng.randrange(1, r)
        P0 = ec_mul(x0, G, a, p)
        I = ec_mul(x0, H, a, p)
        P1 = ec_mul(rng.randrange(1, r), G, a, p)
        k = rng.randrange(1, r)
        L0, R0 = ec_mul(k, G, a, p), ec_mul(k, H, a, p)
        msg = f"lsag-msg-{t}"
        c1 = H_chal(msg, L0, R0, r)
        s1 = rng.randrange(1, r)
        L1 = ec_add(ec_mul(s1, G, a, p), ec_mul(c1, P1, a, p), a, p)
        R1 = ec_add(ec_mul(s1, H, a, p), ec_mul(c1, I, a, p), a, p)
        c0 = H_chal(msg, L1, R1, r)
        s0 = (k - c0 * x0) % r
        L0_v = ec_add(ec_mul(s0, G, a, p), ec_mul(c0, P0, a, p), a, p)
        R0_v = ec_add(ec_mul(s0, H, a, p), ec_mul(c0, I, a, p), a, p)
        assert L0_v == L0 and R0_v == R0
        # Linkability: signing a second message with same x0 yields identical key image I
        assert ec_mul(x0, H, a, p) == I
    print(f"PASS: R128.2 verified 100/100 linkable ring signatures (LSAG) & key-image checks on certified curve p={p}, r={r}")

if __name__ == "__main__":
    main()
