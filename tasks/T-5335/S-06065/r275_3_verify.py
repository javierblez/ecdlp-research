#!/usr/bin/env python3
"""Verify 20/20 256-bit secp256k1 two-point KZG multi-opening quotient identities."""
import hashlib
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

for i in range(20):
    a0, a1, a2, a3 = [h256(f"k2-a-{i}-{j}") for j in range(4)]
    x, z1, z2 = h256(f"k2-x-{i}"), h256(f"k2-z1-{i}"), h256(f"k2-z2-{i}")
    f = lambda t: (a0 + a1 * t + a2 * t * t + a3 * pow(t, 3, n)) % n
    lhs = ((z2 - z1) * (f(x) - f(z1)) - (x - z1) * (f(z2) - f(z1))) % n
    rhs = ((z2 - z1) * (x - z1) * (x - z2) * (a2 + a3 * (x + z1 + z2))) % n
    assert lhs == rhs
print("PASS: 20/20 256-bit secp256k1 two-point KZG multi-opening quotients verified")
