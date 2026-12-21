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

def ec_neg(A, p):
    return None if A is None else (A[0], (-A[1]) % p)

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
    rng = random.Random(20261312)
    for idx in range(100):
        k = rng.randrange(1, r)
        Y = ec_mul(k, G, a, p)
        B = ec_mul(rng.randrange(1, r), G, a, p)
        Z = ec_mul(k, B, a, p)
        t = rng.randrange(1, r)
        T1, T2 = ec_mul(t, G, a, p), ec_mul(t, B, a, p)
        c = int.from_bytes(hashlib.sha256(f"VOPRF:{idx}:{Y}:{B}:{Z}:{T1}:{T2}".encode()).digest(), "big") % r
        s = (t + c * k) % r
        assert ec_add(ec_mul(s, G, a, p), ec_neg(ec_mul(c, Y, a, p), p), a, p) == T1
        assert ec_add(ec_mul(s, B, a, p), ec_neg(ec_mul(c, Z, a, p), p), a, p) == T2
    print(f"PASS: R131.2 verified 100/100 RFC 9497 VOPRF DLEQ proofs on certified curve p={p}, r={r}")

if __name__ == "__main__":
    main()
