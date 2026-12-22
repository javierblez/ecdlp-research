#!/usr/bin/env python3
"""Verify 30/30 128-bit secp256k1 2D GLV Babai scalar decompositions k = k1 + k2*lam mod n."""
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam = 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72
a1 = 0x3086d221a7d46bcde86c90e49284eb15
b1 = -0xe4437ed6010e88286f547fa90abfe4c3
a2 = 0x114ca50f7a8e2f3f657c1108d9d44cfd8
b2 = 0x3086d221a7d46bcde86c90e49284eb15
assert (a1 + b1 * lam) % n == 0
assert (a2 + b2 * lam) % n == 0
assert a1 * b2 - b1 * a2 == n

for i in range(1, 31):
    k = (i * 0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF + 17) % n
    c1 = (b2 * k + n // 2) // n
    c2 = (-b1 * k + n // 2) // n
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    assert (k1 + k2 * lam) % n == k
    assert abs(k1) < (1 << 128) and abs(k2) < (1 << 128)
print("PASS: 30/30 128-bit secp256k1 2D GLV Babai scalar decompositions verified")
