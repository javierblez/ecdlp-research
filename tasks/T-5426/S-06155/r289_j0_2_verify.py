#!/usr/bin/env python3
"""Verify degree-3 endomorphism psi = 2*phi + 1 satisfies psi^2 = -3 on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1",
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
     0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72),
    ("BLS12-381",
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001,
     0xac45a4010001a40200000000ffffffff),
]
for name, n, phi in curves:
    psi = (2 * phi + 1) % n
    assert (psi * psi) % n == (-3) % n
print("PASS: Degree-3 CM endomorphism (2*phi + 1)^2 == -3 verified on secp256k1 and BLS12-381")
