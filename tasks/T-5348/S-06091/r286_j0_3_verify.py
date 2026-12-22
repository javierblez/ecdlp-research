#!/usr/bin/env python3
"""Verify weight-12 modular scaling of j=0 Weierstrass discriminant Delta = -432*b^2 on secp256k1 & BLS12-381."""
p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

for name, p, b in [("secp256k1", p_secp, 7), ("BLS12-381", p_bls, 4)]:
    delta0 = (-432 * b * b) % p
    assert delta0 != 0
    for u in range(1, 26):
        b_tw = (b * pow(u, 6, p)) % p
        delta_tw = (-432 * b_tw * b_tw) % p
        assert delta_tw == (pow(u, 12, p) * delta0) % p
print("PASS: Weight-12 discriminant scaling verified on secp256k1 (25/25) and BLS12-381 (25/25)")
