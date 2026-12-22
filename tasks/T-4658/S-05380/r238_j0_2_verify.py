#!/usr/bin/env python3
"""Self-contained verifier for exact 256-bit secp256k1 Montgomery REDC modular multiplication (R = 2^256)."""
import random

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
RAD = 1 << 256
MASK = RAD - 1
RINV = pow(RAD, -1, N)
N_PRIME = (-pow(N, -1, RAD)) % RAD
assert (RAD * RINV - N * N_PRIME) % (RAD * N) == 1 or (RAD * RINV - 1) % N == 0
# Exact integer Bezout check: R*Rinv - N*n' = 1 mod R and mod N
assert (RAD * RINV) % N == 1 and (-N * N_PRIME) % RAD == 1

def redc(T):
    m = ((T & MASK) * N_PRIME) & MASK
    u = (T + m * N) >> 256
    return u - N if u >= N else u

R2_MOD_N = (RAD * RAD) % N
def to_mont(a): return redc(a * R2_MOD_N)
def from_mont(aM): return redc(aM)

rng = random.Random(238101)
for i in range(20):
    a = rng.randrange(0, N)
    b = rng.randrange(0, N)
    aM = to_mont(a)
    bM = to_mont(b)
    assert aM == (a * RAD) % N
    cM = redc(aM * bM)
    assert cM == (a * b * RAD) % N
    assert from_mont(cM) == (a * b) % N

print("PASS: Exact 256-bit secp256k1 Montgomery REDC multiplication and round-trip verified on 20/20 instances.")
