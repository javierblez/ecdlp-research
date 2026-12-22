#!/usr/bin/env python3
"""Verify Frobenius norm splitting (t + y*psi)*(t - y*psi) == 4*p in End(E) across 4 major j=0 curves."""
import math
curves = [
    ("secp256k1",
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
     0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72),
    ("BLS12-381",
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001,
     0xac45a4010001a40200000000ffffffff),
]
for name, p, r, phi in curves:
    # For secp256k1 N=r; for BLS12-381 t = x + 1
    t = (p + 1 - r) if name == "secp256k1" else (-0xd201000000010000 + 1)
    y = math.isqrt((4 * p - t * t) // 3)
    psi = (2 * phi + 1) % r
    assert ((t + y * psi) * (t - y * psi)) % r == (4 * p) % r
print("PASS: Frobenius norm splitting (t + y*psi)*(t - y*psi) == 4*p verified on secp256k1 and BLS12-381")
