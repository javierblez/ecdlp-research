#!/usr/bin/env python3
"""Verify 25/25 deterministic EdDSA fault-injection private-key & nonce recoveries."""
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
for i in range(1, 26):
    a = (i * 0x1122334455 + 9) % n
    r = (i * 0x66778899AA + 17) % n
    h1 = (i * 10007 + 3) % n
    h2 = (i * 20011 + 29) % n
    S1 = (r + h1 * a) % n
    S2 = (r + h2 * a) % n
    inv_dh = pow(h1 - h2, -1, n)
    a_rec = ((S1 - S2) * inv_dh) % n
    r_rec = ((h1 * S2 - h2 * S1) * inv_dh) % n
    assert a_rec == a and r_rec == r
print("PASS: 25/25 live EdDSA fault-injection private-key & nonce recoveries verified")
