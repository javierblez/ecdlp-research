#!/usr/bin/env python3
"""Verify Renes-Costello-Batina j=0 exception-free completeness at infinity (0:Y:0) and 2-torsion (X:0:Z)."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4),
]
for name, p, b in curves:
    def rcb_dbl(X, Y, Z):
        Y2, Z2 = (Y * Y) % p, (Z * Z) % p
        return (
            (2 * X * Y * (Y2 - 9 * b * Z2)) % p,
            (Y2 * Y2 + 18 * b * Y2 * Z2 - 27 * b * b * Z2 * Z2) % p,
            (8 * Y2 * Y * Z) % p,
        )
    # Infinity (0 : Y : 0) -> (0 : Y^4 : 0) with Y^4 != 0
    for Y in range(1, 16):
        X3, Y3, Z3 = rcb_dbl(0, Y, 0)
        assert X3 == 0 and Z3 == 0 and Y3 == pow(Y, 4, p) and Y3 != 0
    # 2-torsion (X : 0 : Z) -> (0 : -27*b^2*Z^4 : 0) with Y3 != 0
    for Z in range(1, 16):
        X3, Y3, Z3 = rcb_dbl(12345, 0, Z)
        assert X3 == 0 and Z3 == 0 and Y3 == (-27 * b * b * pow(Z, 4, p)) % p and Y3 != 0
print("PASS: RCB j=0 exception-free completeness at infinity & 2-torsion verified on secp256k1 and BLS12-381")
