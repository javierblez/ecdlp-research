#!/usr/bin/env python3
"""Verify dual CM endomorphism phi_hat = -1 - phi and deg(a + b*phi) = a^2 - a*b + b^2 on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1",
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
     0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72),
    ("BLS12-381",
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001,
     0xac45a4010001a40200000000ffffffff),
]
for name, n, phi in curves:
    phi_hat = (-1 - phi) % n
    assert (phi + phi_hat) % n == (-1) % n
    assert (phi * phi_hat) % n == 1
    for k in range(1, 26):
        a, b = k * 701 + 3, k * 419 - 11
        assert ((a + b * phi) * (a + b * phi_hat)) % n == (a * a - a * b + b * b) % n
print("PASS: Dual CM endomorphism & degree formula verified on secp256k1 (25/25) and BLS12-381 (25/25)")
