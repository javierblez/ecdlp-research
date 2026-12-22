#!/usr/bin/env python3
"""Verify 25/25 256-bit secp256k1 GLV Babai-rounding decompositions with |k1|, |k2| < 2^128."""
import hashlib

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
v11, v12 = 0x3086d221a7d46bcde86c90e49284eb15, -0xe4437ed6010e88286f547fa90abfe4c3
v21, v22 = 0x114ca50f7a8e2f3f657c1108d9d44cfd8, 0x3086d221a7d46bcde86c90e49284eb15

assert (v11 + v12 * lam) % n == 0
assert (v21 + v22 * lam) % n == 0
q1 = (v11 + v12 * lam) // n
q2 = (v21 + v22 * lam) // n
det = v11 * v22 - v12 * v21
assert det == n

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

for i in range(25):
    k = h256(f"glv-k-{i}")
    c1 = (v22 * k + n // 2) // n
    c2 = (-v12 * k + n // 2) // n
    k1 = k - c1 * v11 - c2 * v21
    k2 = -c1 * v12 - c2 * v22
    assert (k1 + k2 * lam) - k == -(c1 * q1 + c2 * q2) * n
    assert (k1 + k2 * lam) % n == k
    assert abs(k1) < (1 << 128) and abs(k2) < (1 << 128)
print("PASS: 25/25 256-bit secp256k1 GLV Babai decompositions verified with exact congruence & |k1|,|k2| < 2^128")
