#!/usr/bin/env python3
"""Verify Eisenstein trace 2*a - b and norm a^2 - a*b + b^2 mod secp256k1 & BLS12-381 orders."""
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
    w2 = (w * w) % n
    for k in range(1, 26):
        a, b = k * 997 + 13, k * 613 - 29
        alpha = (a + b * w) % n
        alpha_bar = (a + b * w2) % n
        assert (alpha + alpha_bar) % n == (2 * a - b) % n
        assert (alpha * alpha_bar) % n == (a * a - a * b + b * b) % n
print("PASS: Eisenstein trace & norm identities verified on secp256k1 (25/25) and BLS12-381 (25/25)")
