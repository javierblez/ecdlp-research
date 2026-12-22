#!/usr/bin/env python3
"""Verify CM [omega] order-3 invariance of the Fermat cubic u^3 + v^3 = c and orbit transport to Weierstrass."""
primes = [103, 127, 151, 163, 193, 211]
total = 0
for p in primes:
    assert p % 3 == 1
    # Find primitive cube root of unity omega mod p
    omega = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    assert pow(omega, 3, p) == 1
    c = 5
    cnt = 0
    for u in range(1, p):
        v3 = (c - pow(u, 3, p)) % p
        for v in range(1, p):
            if pow(v, 3, p) == v3 and (u + v) % p != 0:
                ou, ov = (omega * u) % p, (omega * v) % p
                assert (pow(ou, 3, p) + pow(ov, 3, p)) % p == c % p
                x1 = (12 * c * pow(u + v, -1, p)) % p
                y1 = (36 * c * (u - v) * pow(u + v, -1, p)) % p
                x2 = (12 * c * pow(ou + ov, -1, p)) % p
                y2 = (36 * c * (ou - ov) * pow(ou + ov, -1, p)) % p
                assert x2 == (omega * omega * x1) % p and y2 == y1
                cnt += 1; total += 1
                break
        if cnt >= 10:
            break
    assert cnt >= 8
print(f"PASS: Verified {total} CM [omega] order-3 Fermat-to-Weierstrass orbit transports across {len(primes)} primes")
