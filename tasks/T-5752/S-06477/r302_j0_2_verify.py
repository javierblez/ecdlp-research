#!/usr/bin/env python3
"""Verify Jacobian mixed-addition X3 = R^2 - H^3 - 2*X1*H^2 = R^2 - H^2*(X1 + U2) on secp256k1 & BLS12-381."""
primes = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab),
]
for name, p in primes:
    for i in range(1, 26):
        X1, U2, Rval = (i * 1009 + 3) % p, (i * 2017 + 7) % p, (i * 3023 + 11) % p
        H = (U2 - X1) % p
        lhs = (Rval*Rval - pow(H, 3, p) - 2*X1*H*H) % p
        rhs = (Rval*Rval - H*H*(X1 + U2)) % p
        assert lhs == rhs
print("PASS: Jacobian mixed-addition X3 identity verified on secp256k1 (25/25) and BLS12-381 (25/25)")
