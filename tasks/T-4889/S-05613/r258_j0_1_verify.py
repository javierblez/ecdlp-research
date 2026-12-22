#!/usr/bin/env python3
"""Self-contained verifier for R258_j0.1: Karatsuba 6-mul F_{p^6} arithmetic on BLS12-381 (xi = 1 + u)."""
import random

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
XI = (1, 1)  # 1 + u in F_{p^2} = F_p[u]/(u^2 + 1)

def fp2_add(a, b): return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)
def fp2_sub(a, b): return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P)

def fp6_schoolbook(A, B):
    a0, a1, a2 = A
    b0, b1, b2 = B
    c0 = fp2_add(fp2_mul(a0, b0), fp2_mul(XI, fp2_add(fp2_mul(a1, b2), fp2_mul(a2, b1))))
    c1 = fp2_add(fp2_add(fp2_mul(a0, b1), fp2_mul(a1, b0)), fp2_mul(XI, fp2_mul(a2, b2)))
    c2 = fp2_add(fp2_add(fp2_mul(a0, b2), fp2_mul(a1, b1)), fp2_mul(a2, b0))
    return (c0, c1, c2)

def fp6_karatsuba(A, B):
    a0, a1, a2 = A
    b0, b1, b2 = B
    v0 = fp2_mul(a0, b0)
    v1 = fp2_mul(a1, b1)
    v2 = fp2_mul(a2, b2)
    c0 = fp2_add(v0, fp2_mul(XI, fp2_sub(fp2_sub(fp2_mul(fp2_add(a1, a2), fp2_add(b1, b2)), v1), v2)))
    c1 = fp2_add(fp2_sub(fp2_sub(fp2_mul(fp2_add(a0, a1), fp2_add(b0, b1)), v0), v1), fp2_mul(XI, v2))
    c2 = fp2_add(fp2_sub(fp2_sub(fp2_mul(fp2_add(a0, a2), fp2_add(b0, b2)), v0), v2), v1)
    return (c0, c1, c2)

def main():
    rng = random.Random(202604381)
    for _ in range(100):
        A = tuple((rng.randrange(P), rng.randrange(P)) for _ in range(3))
        B = tuple((rng.randrange(P), rng.randrange(P)) for _ in range(3))
        assert fp6_karatsuba(A, B) == fp6_schoolbook(A, B)
    print("BLS12_381_FP6_KARATSUBA=100/100")
    print("PASS: R258_j0.1 Karatsuba 6-mul F_{p^6} identity verified on BLS12-381.")

if __name__ == "__main__":
    main()
