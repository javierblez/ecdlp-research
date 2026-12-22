#!/usr/bin/env python3
"""Verify CM [omega] equivariance of j=0 x-only doubling on secp256k1 & BLS12-381."""
def verify(name, p, b, omega):
    assert pow(omega, 3, p) == 1 and omega != 1
    for k in range(1, 26):
        x = (k * 1000003 + 7) % p
        ox = (omega * x) % p
        num = (pow(x, 4, p) - 8 * b * x) % p
        num_o = (pow(ox, 4, p) - 8 * b * ox) % p
        den = (4 * (pow(x, 3, p) + b)) % p
        den_o = (4 * (pow(ox, 3, p) + b)) % p
        assert num_o == (omega * num) % p and den_o == den

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
beta_secp = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
beta_bls = pow(2, (p_bls - 1) // 3, p_bls)

verify("secp256k1", p_secp, 7, beta_secp)
verify("BLS12-381", p_bls, 4, beta_bls)
print("PASS: CM [omega] x-only doubling equivariance verified on secp256k1 (25/25) and BLS12-381 (25/25)")
