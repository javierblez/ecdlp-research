#!/usr/bin/env python3
"""Verify CM [omega] stability of j=0 4-torsion psi_4 and phi_2 on secp256k1 & BLS12-381."""
p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
beta_secp = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
beta_bls = pow(2, (p_bls - 1) // 3, p_bls)

for name, p, b, w in [("secp256k1", p_secp, 7, beta_secp), ("BLS12-381", p_bls, 4, beta_bls)]:
    assert pow(w, 3, p) == 1
    for k in range(1, 26):
        x = (k * 77777 + 3) % p
        wx = (w * x) % p
        f4 = lambda u: (pow(u, 6, p) + 20 * b * pow(u, 3, p) - 8 * b * b) % p
        phi2 = lambda u: (pow(u, 4, p) - 8 * b * u) % p
        assert f4(wx) == f4(x)
        assert phi2(wx) == (w * phi2(x)) % p
print("PASS: CM [omega] stability of j=0 4-torsion psi_4 and phi_2 verified on secp256k1 (25/25) and BLS12-381 (25/25)")
