#!/usr/bin/env python3
"""Self-contained verifier for Fp2 = Fp[u]/(u^2+1) Karatsuba mul, 2M squaring, and norm multiplicativity on BLS12-381."""
import random

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
assert p % 4 == 3  # so u^2 + 1 is irreducible over F_p

def fp2_mul_schoolbook(x, y):
    a, b = x; c, d = y
    return ((a * c - b * d) % p, (a * d + b * c) % p)

def fp2_mul_karatsuba(x, y):
    a, b = x; c, d = y
    t0 = (a * c) % p
    t1 = (b * d) % p
    t2 = ((a + b) * (c + d)) % p
    return ((t0 - t1) % p, (t2 - t0 - t1) % p)

def fp2_sqr_2m(x):
    a, b = x
    return (((a + b) * (a - b)) % p, (2 * a * b) % p)

def fp2_norm(x):
    a, b = x
    return (a * a + b * b) % p

rng = random.Random(223001)
for i in range(20):
    x = (rng.randrange(1, p), rng.randrange(1, p))
    y = (rng.randrange(1, p), rng.randrange(1, p))
    assert fp2_mul_karatsuba(x, y) == fp2_mul_schoolbook(x, y)
    assert fp2_sqr_2m(x) == fp2_mul_schoolbook(x, x)
    assert fp2_norm(fp2_mul_karatsuba(x, y)) == (fp2_norm(x) * fp2_norm(y)) % p

print("PASS: Fp2 Karatsuba multiplication, 2M complex squaring, and norm multiplicativity verified on 20/20 381-bit BLS12-381 instances.")
