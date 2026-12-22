#!/usr/bin/env python3
"""Verify curve/twist order product (p+1-t)*(p+1+t) == (p-1)^2 + 3*y^2 on secp256k1, BLS12-381, BN254, and Pallas."""
import math

curves = [
    ("secp256k1",
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
    ("BLS12-381",
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab + 1 - (-0xd201000000010000 + 1)),
    ("BN254",
     0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47,
     0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001),
    ("Pallas",
     0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001,
     0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001),
]

for name, p, N in curves:
    t = p + 1 - N
    y = math.isqrt((4 * p - t * t) // 3)
    assert (p + 1 - t) * (p + 1 + t) == (p - 1) ** 2 + 3 * y * y
print("PASS: Exact curve/twist order product (p+1-t)*(p+1+t) == (p-1)^2 + 3*y^2 verified on 4/4 major j=0 curves")
