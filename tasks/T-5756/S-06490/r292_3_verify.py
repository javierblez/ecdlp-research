#!/usr/bin/env python3
"""Verify 25/25 Montgomery square-and-multiply modular exponentiations mod p_secp."""
Rad = 1 << 256
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N_prime = (-pow(N, -1, Rad)) % Rad
R2 = (Rad * Rad) % N

def mont_mul(x, y):
    T = x * y
    m = ((T & (Rad - 1)) * N_prime) & (Rad - 1)
    u = (T + m * N) >> 256
    return u - N if u >= N else u

for i in range(1, 26):
    a = (i * 0x1234567 + 11) % N
    e = i * 97 + 13
    base = mont_mul(a, R2)
    acc = mont_mul(1, R2)
    ee = e
    while ee:
        if ee & 1: acc = mont_mul(acc, base)
        base = mont_mul(base, base)
        ee >>= 1
    res = mont_mul(acc, 1)
    assert res == pow(a, e, N)
print("PASS: 25/25 Montgomery square-and-multiply exponentiations verified mod p_secp")
