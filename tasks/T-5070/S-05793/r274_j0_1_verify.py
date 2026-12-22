#!/usr/bin/env python3
"""Verify forward Fermat cubic u^3 + v^3 = c -> j=0 Weierstrass y^2 = x^3 - 432*c^2 birational map over F_p."""
primes = [103, 127, 151, 163, 193, 211]
total = 0
for p in primes:
    c = 5
    b = (-432 * c * c) % p
    cnt = 0
    for u in range(1, p):
        v3 = (c - pow(u, 3, p)) % p
        # Check if v3 is a cube mod p
        for v in range(1, p):
            if pow(v, 3, p) == v3 and (u + v) % p != 0:
                X = (12 * c) % p
                Y = (36 * c * (u - v)) % p
                Z = (u + v) % p
                assert (Y * Y * Z) % p == (pow(X, 3, p) + b * pow(Z, 3, p)) % p
                x = (X * pow(Z, -1, p)) % p
                y = (Y * pow(Z, -1, p)) % p
                assert (y * y) % p == (pow(x, 3, p) + b) % p
                cnt += 1
                total += 1
                break
        if cnt >= 15:
            break
    assert cnt >= 10, f"Too few points for p={p}"
print(f"PASS: Verified {total} exact Fermat-to-j0-Weierstrass birational point maps across {len(primes)} primes")
