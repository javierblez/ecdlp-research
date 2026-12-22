#!/usr/bin/env python3
"""Self-contained verifier for 512-bit -> 256-bit Barrett modular reduction on secp256k1 prime P."""
import random

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
K = 256
R2 = 1 << (2 * K)
MU = R2 // N
ERR = R2 - MU * N
assert 0 <= ERR < N

def barrett_reduce(x):
    q = (x * MU) >> (2 * K)
    r = x - q * N
    assert 0 <= r < 3 * N
    while r >= N:
        r -= N
    return r

rng = random.Random(242101)
for i in range(20):
    a = rng.randrange(0, N)
    b = rng.randrange(0, N)
    x = a * b
    assert barrett_reduce(x) == x % N

print("PASS: Exact 512-bit -> 256-bit Barrett modular reduction (0 <= r_raw < 3N) verified on 20/20 secp256k1 products.")
