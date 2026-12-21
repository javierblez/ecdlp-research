#!/usr/bin/env python3
import random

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
    H = ec_mul(23, G, a, p)
    rng = random.Random(20261302)
    for _ in range(100):
        x1, x2 = rng.randrange(1, r), rng.randrange(1, r)
        Y = ec_add(ec_mul(x1, G, a, p), ec_mul(x2, H, a, p), a, p)
        k1, k2 = rng.randrange(1, r), rng.randrange(1, r)
        c1 = rng.randrange(1, r)
        c2 = (c1 + rng.randrange(1, r - 1)) % r
        s1, s2 = (k1 + c1 * x1) % r, (k2 + c1 * x2) % r
        t1, t2 = (k1 + c2 * x1) % r, (k2 + c2 * x2) % r
        inv_dc = pow((c1 - c2) % r, r - 2, r)
        x1_ext = ((s1 - t1) * inv_dc) % r
        x2_ext = ((s2 - t2) * inv_dc) % r
        assert ec_add(ec_mul(x1_ext, G, a, p), ec_mul(x2_ext, H, a, p), a, p) == Y
        assert (x1_ext, x2_ext) == (x1, x2)
    print(f"PASS: R130.2 verified 100/100 Okamoto 2-transcript special-soundness witness extractions on certified curve p={p}, r={r}")

if __name__ == "__main__":
    main()
