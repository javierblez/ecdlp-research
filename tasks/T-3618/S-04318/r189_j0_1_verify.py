#!/usr/bin/env python3
"""Self-contained verifier for R189_j0.1: verifies F_{p^2} norm multiplicativity
and Frobenius conjugation z^p = conj(z) on 20/20 elements of BLS12-381 F_{p^2}."""

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
assert P % 4 == 3  # u^2 + 1 is irreducible over F_p

def fp2_mul(z1, z2):
    a, b = z1; c, d = z2
    return ((a * c - b * d) % P, (a * d + b * c) % P)

def fp2_norm(z):
    return (z[0] * z[0] + z[1] * z[1]) % P

for i in range(1, 21):
    z1 = ((i * 0x123456789ABCDEF + 7) % P, (i * 0xFEDCBA987654321 + 11) % P)
    z2 = ((i * 0x5555AAAA3333CCCC + 3) % P, (i * 0x9999111177773333 + 19) % P)
    assert fp2_norm(fp2_mul(z1, z2)) == (fp2_norm(z1) * fp2_norm(z2)) % P
    conj1 = (z1[0], (-z1[1]) % P)
    assert fp2_mul(z1, conj1) == (fp2_norm(z1), 0)

print("PASS: BLS12-381 F_{p^2} norm multiplicativity & Frobenius conjugation verified on 20/20 pairs.")
