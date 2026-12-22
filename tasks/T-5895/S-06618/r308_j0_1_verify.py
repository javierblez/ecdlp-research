#!/usr/bin/env python3
"""Verify RFC 9380 Simplified-SWU identity g(t*x1) = t^3*g(x1) on the secp256k1 3-isogenous curve E' (RFC 9380 Section 8.7)."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
B = 1771
Z = (-11) % p
assert pow(Z, (p - 1) // 2, p) == p - 1  # Z = -11 is a non-square mod p_secp

g = lambda x: (pow(x, 3, p) + A * x + B) % p
invA = pow(A, -1, p)

hits = 0
for i in range(1, 51):
    u = (i * 1009 + 7) % p
    t = (Z * u * u) % p
    denom = (t * t + t) % p
    x1 = (-B * invA * (1 + pow(denom, -1, p))) % p
    x2 = (t * x1) % p
    g1, g2 = g(x1), g(x2)
    assert g2 == (pow(t, 3, p) * g1) % p
    # At least one of g1, g2 must be a quadratic residue!
    is_sq1 = pow(g1, (p - 1) // 2, p) == 1
    is_sq2 = pow(g2, (p - 1) // 2, p) == 1
    assert is_sq1 or is_sq2
    hits += 1
print(f"PASS: RFC 9380 Simplified-SWU identity & constant-time square guarantee verified on secp256k1 E' ({hits}/50)")
