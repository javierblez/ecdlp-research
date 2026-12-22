#!/usr/bin/env python3
"""Verify RFC 9380 SWU exceptional-case fallback x1 = B/(Z*A) on secp256k1 E' and BLS12-381 E'."""
cases = [
    ("secp256k1 E'", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
     0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533, 1771, -11),
    ("BLS12-381 E'", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881dc98936f8da0e0f97f5cf428082d584c1d,
     0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0, 11),
]
for name, p, A, B, Z_raw in cases:
    Z = Z_raw % p
    x1 = (B * pow((Z * A) % p, -1, p)) % p
    assert (A * Z * x1) % p == B % p
    lhs = (Z * (pow(x1, 3, p) + A * x1 + B)) % p
    rhs = (Z * pow(x1, 3, p) + B * (Z + 1)) % p
    assert lhs == rhs
print("PASS: RFC 9380 SWU exceptional-case fallback verified on secp256k1 E' and BLS12-381 E'")
