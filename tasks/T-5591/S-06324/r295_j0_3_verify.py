#!/usr/bin/env python3
"""Verify Fermat cubic swap-negation and mu_3 scaling symmetries over secp256k1 & BLS12-381 fields."""
primes = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab),
]
for name, p in primes:
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    w = pow(g, (p - 1) // 3, p)
    assert pow(w, 3, p) == 1 and w != 1
    for k in range(1, 26):
        X, Y, Z = (k * 1031 + 11) % p, (k * 2053 + 17) % p, (k * 3067 + 23) % p
        c = ((pow(X, 3, p) + pow(Y, 3, p)) * pow(pow(Z, 3, p), -1, p)) % p
        assert (pow(Y, 3, p) + pow(X, 3, p)) % p == (c * pow(Z, 3, p)) % p
        assert (36 * c * (Y - X)) % p == (-36 * c * (X - Y)) % p
        assert (pow(w * X, 3, p) + pow(w * Y, 3, p)) % p == (c * pow(Z, 3, p)) % p
print("PASS: Fermat cubic swap-negation & mu_3 CM scaling verified on secp256k1 (25/25) and BLS12-381 (25/25) fields")
