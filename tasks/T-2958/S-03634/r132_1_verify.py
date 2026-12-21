#!/usr/bin/env python3
import hashlib, random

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

def main():
    p, a, b, r = 1543, 3, 7, 1567
    for x in range(1, p):
        rhs = (x**3 + a*x + b) % p
        if pow(rhs, (p-1)//2, p) == 1:
            G = (x, pow(rhs, (p+1)//4, p))
            if ec_mul(r, G, a, p) is None: break
    rng = random.Random(20261321)
    for t in range(100):
        sa, sb = rng.randrange(1, r), rng.randrange(1, r)
        xa, yb = rng.randrange(1, r), rng.randrange(1, r)
        B, Y = ec_mul(sb, G, a, p), ec_mul(yb, G, a, p)
        d = int.from_bytes(hashlib.sha256(f"HMQV-d:{t}".encode()).digest(), "big") % r
        e = int.from_bytes(hashlib.sha256(f"HMQV-e:{t}".encode()).digest(), "big") % r
        sig_A = ec_mul((xa + d * sa) % r, ec_add(Y, ec_mul(e, B, a, p), a, p), a, p)
        direct = ec_mul(((xa + d * sa) * (yb + e * sb)) % r, G, a, p)
        assert sig_A == direct
    print(f"PASS: R132.1 verified 100/100 HMQV Alice implicit-signature session keys on certified curve p={p}, r={r}")

if __name__ == "__main__":
    main()
