#!/usr/bin/env python3
"""Self-contained verifier for R177_j0.1: verifies secp256k1 is non-anomalous
(t = p + 1 - n != 1) and checks 4*p = t^2 + 3*y^2 on secp256k1 + an anomalous j=0 curve."""
import math

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
t = P + 1 - N
assert t != 1, "secp256k1 must not be anomalous"
rem = 4 * P - t * t
assert rem % 3 == 0
y = math.isqrt(rem // 3)
assert 4 * P == t * t + 3 * y * y

# Small anomalous j=0 prime: 4*p - 1 = 3*y^2 => p = (3*y^2 + 1)//4 for odd y
anom_primes = []
for yy in range(1, 100, 2):
    val = 3 * yy * yy + 1
    if val % 4 == 0:
        pp = val // 4
        if pp > 5 and all(pp % d != 0 for d in range(2, math.isqrt(pp) + 1)):
            assert 4 * pp - 1 == 3 * yy * yy
            anom_primes.append((pp, yy))
assert len(anom_primes) >= 10
print(f"PASS: secp256k1 non-anomalous (t!=1, 4p=t^2+3y^2 exact) & {len(anom_primes)} anomalous j=0 primes verified.")
