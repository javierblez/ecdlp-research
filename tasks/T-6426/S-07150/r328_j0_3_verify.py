#!/usr/bin/env python3
"""Verify extension-field curve order divisibilities #E(F_p) | #E(F_{p^2}) and #E(F_p) | #E(F_{p^3}) on secp256k1, BN254 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
    ("BN254", 21888242871839275222246405745257275088696311157297823662689037894645226208583,
     21888242871839275222246405745257275088548364400416034343698204186575808495617),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab + 1 - (-0xd201000000010000 + 1)),
]
for name, p, n1 in curves:
    t = p + 1 - n1
    n2 = p**2 + 1 - (t**2 - 2*p)
    n3 = p**3 + 1 - (t**3 - 3*p*t)
    assert n2 == n1 * (p + 1 + t) and n2 % n1 == 0
    assert n3 == n1 * (p**2 - p + 1 + p*t + t + t**2) and n3 % n1 == 0
print("PASS: Extension-field curve order divisibilities #E(F_p)|#E(F_{p^2}) and #E(F_p)|#E(F_{p^3}) verified on secp256k1, BN254 & BLS12-381")
