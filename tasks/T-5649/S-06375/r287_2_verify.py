#!/usr/bin/env python3
"""Verify 25/25 two-signature ECDSA private-key eliminations and reused-nonce key recoveries on secp256k1."""
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
for i in range(1, 26):
    d = (i * 0x1234567 + 19) % n
    k1, k2 = (i * 1009 + 3) % n, (i * 2017 + 7) % n
    r1, r2 = (i * 3023 + 11) % n, (i * 4001 + 13) % n
    h1, h2 = (i * 5003 + 17) % n, (i * 6007 + 23) % n
    s1 = (pow(k1, -1, n) * (h1 + r1 * d)) % n
    s2 = (pow(k2, -1, n) * (h2 + r2 * d)) % n
    assert ((s1 * r2) * k1 - (s2 * r1) * k2) % n == (h1 * r2 - h2 * r1) % n
    # Reused nonce case: r1 = r2, k1 = k2
    s2_reuse = (pow(k1, -1, n) * (h2 + r1 * d)) % n
    k_rec = ((h1 - h2) * pow((s1 - s2_reuse) % n, -1, n)) % n
    d_rec = ((s1 * k_rec - h1) * pow(r1, -1, n)) % n
    assert k_rec == k1 and d_rec == d
print("PASS: 25/25 two-signature ECDSA eliminations & reused-nonce key recoveries verified")
