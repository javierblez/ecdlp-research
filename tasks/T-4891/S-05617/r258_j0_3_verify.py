#!/usr/bin/env python3
"""Self-contained verifier for R258_j0.3: exact norm-cofactor inversion in BLS12-381 F_{p^6}."""
import random

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
XI = (1, 1)

def fp2_add(a, b): return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)
def fp2_sub(a, b): return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P)
def fp2_sq(a): return fp2_mul(a, a)
def fp2_cube(a): return fp2_mul(fp2_sq(a), a)
def fp2_inv(a):
    den = pow((a[0]*a[0] + a[1]*a[1]) % P, -1, P)
    return ((a[0]*den) % P, (-a[1]*den) % P)

def fp6_mul(A, B):
    a0, a1, a2 = A
    b0, b1, b2 = B
    c0 = fp2_add(fp2_mul(a0, b0), fp2_mul(XI, fp2_add(fp2_mul(a1, b2), fp2_mul(a2, b1))))
    c1 = fp2_add(fp2_add(fp2_mul(a0, b1), fp2_mul(a1, b0)), fp2_mul(XI, fp2_mul(a2, b2)))
    c2 = fp2_add(fp2_add(fp2_mul(a0, b2), fp2_mul(a1, b1)), fp2_mul(a2, b0))
    return (c0, c1, c2)

def main():
    rng = random.Random(202604383)
    XI2 = fp2_sq(XI)
    for _ in range(100):
        a0 = (rng.randrange(1, P), rng.randrange(P))
        a1 = (rng.randrange(P), rng.randrange(P))
        a2 = (rng.randrange(P), rng.randrange(P))
        c0 = fp2_sub(fp2_sq(a0), fp2_mul(XI, fp2_mul(a1, a2)))
        c1 = fp2_sub(fp2_mul(XI, fp2_sq(a2)), fp2_mul(a0, a1))
        c2 = fp2_sub(fp2_sq(a1), fp2_mul(a0, a2))
        norm = fp2_sub(
            fp2_add(fp2_add(fp2_cube(a0), fp2_mul(XI, fp2_cube(a1))), fp2_mul(XI2, fp2_cube(a2))),
            fp2_mul((3, 0), fp2_mul(XI, fp2_mul(a0, fp2_mul(a1, a2))))
        )
        t_inv = fp2_inv(norm)
        A_inv = (fp2_mul(t_inv, c0), fp2_mul(t_inv, c1), fp2_mul(t_inv, c2))
        assert fp6_mul((a0, a1, a2), A_inv) == ((1, 0), (0, 0), (0, 0))
    print("BLS12_381_FP6_INV=100/100")
    print("PASS: R258_j0.3 exact norm-cofactor inversion verified in BLS12-381 F_{p^6}.")

if __name__ == "__main__":
    main()
