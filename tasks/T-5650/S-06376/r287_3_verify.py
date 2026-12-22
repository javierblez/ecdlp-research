#!/usr/bin/env python3
"""Verify 25/25 known-MSB ECDSA HNP lattice target shifts s*l = (h - s*B*m) + r*d mod n_secp."""
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 1 << 248
for i in range(1, 26):
    d = (i * 0xABCDEF123 + 29) % n
    m = (i * 37 + 5) % 256
    l = (i * 0x123456789ABCDEF + 17) % B
    k = (B * m + l) % n
    r = (i * 7001 + 11) % n
    h = (i * 8009 + 13) % n
    s = (pow(k, -1, n) * (h + r * d)) % n
    assert (s * l) % n == ((h - s * B * m) + r * d) % n
print("PASS: 25/25 known-MSB ECDSA HNP lattice shifts verified mod n_secp")
