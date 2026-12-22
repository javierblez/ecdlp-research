#!/usr/bin/env python3
"""Verify Eisenstein quadratic characteristic equation alpha^2 - (2a-b)*alpha + N(alpha) == 0 on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1",
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
     0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72),
    ("BLS12-381",
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001,
     0xac45a4010001a40200000000ffffffff),
]
for name, n, w in curves:
    assert (w * w + w + 1) % n == 0
    for k in range(1, 26):
        a, b = k * 1009 + 7, k * 503 - 19
        alpha = (a + b * w) % n
        tr = (2 * a - b) % n
        nm = (a * a - a * b + b * b) % n
        assert (alpha * alpha - tr * alpha + nm) % n == 0
print("PASS: Eisenstein quadratic characteristic equation verified on secp256k1 (25/25) and BLS12-381 (25/25)")
