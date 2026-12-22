#!/usr/bin/env python3
"""Verify CM [omega] weight-1 homogeneity f_3(wx1,wx2,wx3) == w*f_3(x1,x2,x3) on secp256k1 & BLS12-381."""
def verify(name, p, b, omega):
    assert pow(omega, 3, p) == 1 and omega != 1
    w2 = (omega * omega) % p
    for k in range(1, 26):
        x1, x2, x3 = (k * 101 + 3) % p, (k * 211 + 7) % p, (k * 307 + 13) % p
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
        e3 = (x1 * x2 * x3) % p
        f0 = (e2 * e2 - 4 * e1 * (e3 + b)) % p
        fw = (pow(w2 * e2, 2, p) - 4 * (omega * e1) * (e3 + b)) % p
        assert fw == (omega * f0) % p

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
beta_secp = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
beta_bls = pow(2, (p_bls - 1) // 3, p_bls)

verify("secp256k1", p_secp, 7, beta_secp)
verify("BLS12-381", p_bls, 4, beta_bls)
print("PASS: CM [omega] weight-1 homogeneity f_3(wx)=w*f_3(x) verified on secp256k1 (25/25) and BLS12-381 (25/25)")
