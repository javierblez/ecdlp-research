#!/usr/bin/env python3
"""Verify inverse j=0 Weierstrass -> Fermat cubic birational map & exact round-trip inversion over 6 primes."""
primes = [103, 127, 151, 163, 193, 211]
total = 0
for p in primes:
    c = 5
    b = (-432 * c * c) % p
    cnt = 0
    for x in range(1, p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0 or pow(rhs, (p - 1) // 2, p) != 1:
            continue
        # Tonelli-Shanks / p = 3 mod 4 or brute small p
        y = next(yy for yy in range(1, p) if (yy * yy) % p == rhs)
        U = (36 * c + y) % p
        V = (36 * c - y) % p
        W = (6 * x) % p
        assert (pow(U, 3, p) + pow(V, 3, p)) % p == (c * pow(W, 3, p)) % p
        # Round-trip back to Weierstrass
        u = (U * pow(W, -1, p)) % p
        v = (V * pow(W, -1, p)) % p
        assert (pow(u, 3, p) + pow(v, 3, p)) % p == c % p
        x_rt = (12 * c * pow(u + v, -1, p)) % p
        y_rt = (36 * c * (u - v) * pow(u + v, -1, p)) % p
        assert x_rt == x and y_rt == y
        cnt += 1; total += 1
        if cnt >= 15:
            break
    assert cnt >= 10
print(f"PASS: Verified {total} exact round-trip j0-Weierstrass <-> Fermat cubic birational maps across {len(primes)} primes")
