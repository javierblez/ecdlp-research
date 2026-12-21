#!/usr/bin/env python3
"""Self-contained verifier for R210_j0: verifies j=0 discriminant non-singularity
Delta = -432*b^2 != 0 (mod p) and sextic twist Delta scaling on secp256k1, BN254,
BLS12-381, and Pasta (Pallas/Vesta)."""

CURVES = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7),
    ("BN254", 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47, 3),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4),
    ("Pallas", 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001, 5),
    ("Vesta", 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001, 5),
]

for name, p, b in CURVES:
    delta = (-432 * b * b) % p
    assert delta != 0
    for u in range(1, 5):
        delta_tw = (-432 * pow(b * pow(u, 6, p), 2, p)) % p
        assert delta_tw == (pow(u, 12, p) * delta) % p

print("PASS: j=0 discriminant non-singularity & u^12 twist scaling verified on secp256k1, BN254, BLS12-381, Pallas, Vesta.")
