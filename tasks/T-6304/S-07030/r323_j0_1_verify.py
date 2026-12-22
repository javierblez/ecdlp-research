#!/usr/bin/env python3
"""Verify BN j=0 CM norm equation 4*p(u) - t(u)^2 = 3*(6*u^2 + 4*u + 1)^2 on BN254 and 50 seeds."""
u_bn254 = 4965661367192848881
p_bn254 = 21888242871839275222246405745257275088696311157297823662689037894645226208583
seeds = [u_bn254] + list(range(-25, 25))
for u in seeds:
    pu = 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1
    tu = 6 * u**2 + 1
    yu = 6 * u**2 + 4 * u + 1
    assert 4 * pu - tu * tu == 3 * yu * yu
    if u == u_bn254:
        assert pu == p_bn254
print("PASS: 51/51 BN CM norm equations verified (including exact Ethereum BN254 prime)")
