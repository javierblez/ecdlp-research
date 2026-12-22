#!/usr/bin/env python3
"""Verify inverse birational map j=0 Weierstrass v^2 = u^3 - 432*c^2 -> Fermat cubic X^3 + Y^3 = c*Z^3 over secp256k1 & BLS12-381 fields."""
primes = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab),
]
for name, p in primes:
    for k in range(1, 26):
        # Pick u, c and find v via Euler criterion or construct from (u, v) -> c^2 = (u^3 - v^2)/432
        u = (k * 1013 + 5) % p
        c = (k * 2027 + 9) % p
        # Choose a valid (u, v) by picking t and setting X, Y -> (u, v)
        X, Y, Z = (k * 1009 + 3) % p, (k * 2017 + 7) % p, (k * 3023 + 11) % p
        c = ((pow(X, 3, p) + pow(Y, 3, p)) * pow(pow(Z, 3, p), -1, p)) % p
        invs = pow((X + Y) % p, -1, p)
        u = (12 * c * Z * invs) % p
        v = (36 * c * (X - Y) * invs) % p
        assert (v * v - (pow(u, 3, p) - 432 * c * c)) % p == 0
        X2 = (36 * c + v) % p
        Y2 = (36 * c - v) % p
        Z2 = (6 * u) % p
        assert (pow(X2, 3, p) + pow(Y2, 3, p)) % p == (c * pow(Z2, 3, p)) % p
print("PASS: Inverse j=0 Weierstrass -> Fermat cubic map verified on secp256k1 (25/25) and BLS12-381 (25/25) fields")
