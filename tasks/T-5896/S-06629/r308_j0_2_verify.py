#!/usr/bin/env python3
"""Verify 50/50 RFC 9380 SWU constant-time square-root witnesses on secp256k1 E' (p = 3 mod 4)."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
B = 1771
Z = (-11) % p
g = lambda x: (pow(x, 3, p) + A * x + B) % p
invA = pow(A, -1, p)
invZ = pow(Z, -1, p)

for i in range(1, 51):
    u = (i * 2017 + 13) % p
    t = (Z * u * u) % p
    x1 = (-B * invA * (1 + pow((t * t + t) % p, -1, p))) % p
    x2 = (t * x1) % p
    g1, g2 = g(x1), g(x2)
    if pow(g1, (p - 1) // 2, p) == 1:
        y = pow(g1, (p + 1) // 4, p)
        assert (y * y) % p == g1
    else:
        # g1 = Z * s^2 -> g2 = (Z^2 * u^3 * s)^2
        s = pow((g1 * invZ) % p, (p + 1) // 4, p)
        assert (Z * s * s) % p == g1
        y2 = (Z * Z * pow(u, 3, p) * s) % p
        assert (y2 * y2) % p == g2
print("PASS: 50/50 RFC 9380 SWU constant-time square-root witnesses verified on secp256k1 E'")
