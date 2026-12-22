#!/usr/bin/env python3
"""Verify j=0 doubling curve-closure polynomial identity (x^6+20bx^3-8b^2)^2 == (x^4-8bx)^3 + 64b(x^3+b)^3 on secp256k1 & BLS12-381."""
p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
for name, p, b in [("secp256k1", p_secp, 7), ("BLS12-381", p_bls, 4)]:
    for k in range(1, 26):
        x = (k * 1000033 + 11) % p
        x3 = pow(x, 3, p)
        lhs = pow((x3 * x3 + 20 * b * x3 - 8 * b * b) % p, 2, p)
        rhs = (pow((x * x3 - 8 * b * x) % p, 3, p) + 64 * b * pow((x3 + b) % p, 3, p)) % p
        assert lhs == rhs
print("PASS: Exact j=0 doubling curve-closure polynomial identity verified on secp256k1 (25/25) and BLS12-381 (25/25)")
