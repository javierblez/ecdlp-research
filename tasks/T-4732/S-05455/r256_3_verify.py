#!/usr/bin/env python3
"""Self-contained verifier for R256.3: multiplicative target-group collision exponent recovery in F_{p^2}^*."""
import random

P = 100019
R_ORD = 1667

def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P)
def fp2_pow(a, e):
    res, base = (1, 0), a
    while e > 0:
        if e & 1: res = fp2_mul(res, base)
        base = fp2_mul(base, base)
        e >>= 1
    return res

def main():
    rng = random.Random(202604343)
    # Find element g of exact prime order R_ORD in F_{p^2}^*
    exp = (P * P - 1) // R_ORD
    g = None
    for a in range(2, 100):
        cand = fp2_pow((a, 1), exp)
        if cand != (1, 0):
            g = cand
            break
    assert g is not None and fp2_pow(g, R_ORD) == (1, 0)
    for _ in range(50):
        k = rng.randrange(1, R_ORD)
        h = fp2_pow(g, k)
        a1 = rng.randrange(1, R_ORD)
        b1 = rng.randrange(1, R_ORD)
        b2 = rng.randrange(1, R_ORD)
        while b2 == b1:
            b2 = rng.randrange(1, R_ORD)
        a2 = (a1 + k * (b1 - b2)) % R_ORD
        assert fp2_mul(fp2_pow(g, a1), fp2_pow(h, b1)) == fp2_mul(fp2_pow(g, a2), fp2_pow(h, b2))
        diff_exp = ((a1 - a2) + k * (b1 - b2)) % R_ORD
        assert diff_exp == 0 and fp2_pow(g, diff_exp) == (1, 0)
        k_rec = ((a2 - a1) * pow(b1 - b2, -1, R_ORD)) % R_ORD
        assert k_rec == k
    print("TARGET_COLLISION_RECOVERIES=50/50")
    print("PASS: R256.3 multiplicative target-group collision exponent recovery verified.")

if __name__ == "__main__":
    main()
