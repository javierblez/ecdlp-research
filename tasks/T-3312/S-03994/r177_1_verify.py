standards = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
    ("P-256", 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff,
     0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551),
    ("Curve25519", (1 << 255) - 19, 8 * ((1 << 252) + 27742317777372353535851937790883648493)),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     ((-0xd201000000010000 - 1)**2 // 3) * 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001),
]
for name, p, order in standards:
    t = p + 1 - order
    assert t != 1 and order != p

print("PASS: Non-anomalous barrier (t != 1, #E != p) verified across secp256k1, NIST P-256, Curve25519, and BLS12-381.")
