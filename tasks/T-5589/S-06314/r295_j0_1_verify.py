#!/usr/bin/env python3
"""Verify projective birational map from Fermat cubic X^3 + Y^3 = c*Z^3 to j=0 Weierstrass v^2 = u^3 - 432*c^2 over secp256k1 & BLS12-381 base fields."""
primes = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab),
]
for name, p in primes:
    for k in range(1, 26):
        X, Y, Z = (k * 1009 + 3) % p, (k * 2017 + 7) % p, (k * 3023 + 11) % p
        c = ((pow(X, 3, p) + pow(Y, 3, p)) * pow(pow(Z, 3, p), -1, p)) % p
        s = (X + Y) % p
        lhs = (pow(36 * c * (X - Y), 2, p) * s) % p
        rhs = (pow(12 * c * Z, 3, p) - 432 * c * c * pow(s, 3, p)) % p
        assert lhs == rhs
        # Also verify affine form u = 12*c*Z/(X+Y), v = 36*c*(X-Y)/(X+Y)
        invs = pow(s, -1, p)
        u = (12 * c * Z * invs) % p
        v = (36 * c * (X - Y) * invs) % p
        assert (v * v - (pow(u, 3, p) - 432 * c * c)) % p == 0
print("PASS: Fermat cubic -> j=0 Weierstrass birational map verified on secp256k1 (25/25) and BLS12-381 (25/25) fields")
