#!/usr/bin/env python3
"""Self-contained verifier for cubic extension Fp3 = Fp[v]/(v^3 - xi) multiplication, Karatsuba cross-term, and squaring over BLS12-381 prime P."""
import random

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
XI = 2  # cubic non-residue test constant

def c_mul(a, b):
    a0, a1, a2 = a; b0, b1, b2 = b
    c0 = (a0 * b0 + (a1 * b2 + a2 * b1) * XI) % P
    c1 = (a0 * b1 + a1 * b0 + a2 * b2 * XI) % P
    c2 = (a0 * b2 + a1 * b1 + a2 * b0) % P
    return (c0, c1, c2)

def c_sqr(a):
    a0, a1, a2 = a
    c0 = (a0 * a0 + 2 * a1 * a2 * XI) % P
    c1 = (2 * a0 * a1 + a2 * a2 * XI) % P
    c2 = (2 * a0 * a2 + a1 * a1) % P
    return (c0, c1, c2)

rng = random.Random(243101)
for i in range(20):
    a = tuple(rng.randrange(1, P) for _ in range(3))
    b = tuple(rng.randrange(1, P) for _ in range(3))
    c = tuple(rng.randrange(1, P) for _ in range(3))
    # 1. Associativity & commutativity of cubic tower mul
    assert c_mul(a, b) == c_mul(b, a)
    assert c_mul(c_mul(a, b), c) == c_mul(a, c_mul(b, c))
    # 2. Sparse squaring matches multiplication
    assert c_sqr(a) == c_mul(a, a)
    # 3. Karatsuba cross-term
    assert ((a[1] + a[2]) * (b[1] + b[2]) - a[1]*b[1] - a[2]*b[2]) % P == (a[1]*b[2] + a[2]*b[1]) % P

print("PASS: Cubic tower Fp[v]/(v^3 - xi) multiplication, associativity, Karatsuba cross-term, and squaring verified on 20/20 BLS12-381 instances.")
