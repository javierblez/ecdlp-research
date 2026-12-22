#!/usr/bin/env python3
"""Verify Eisenstein GLV lattice basis determinant a*(a-b) - b*(-b) == a^2 - a*b + b^2 == n on secp256k1 & BLS12-381."""
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
a_secp = 0x3086d221a7d46bcde86c90e49284eb15
b_secp = -0xe4437ed6010e88286f547fa90abfe4c3
det_secp = a_secp * (a_secp - b_secp) - b_secp * (-b_secp)
assert det_secp == a_secp * a_secp - a_secp * b_secp + b_secp * b_secp == n_secp

# BLS12-381 subgroup order r = x^4 - x^2 + 1 = N(x^2, 1)
x_bls = -0xd201000000010000
r_bls = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
a_bls, b_bls = x_bls * x_bls, 1
det_bls = a_bls * (a_bls - b_bls) - b_bls * (-b_bls)
assert det_bls == a_bls * a_bls - a_bls * b_bls + b_bls * b_bls == r_bls
print("PASS: Exact Eisenstein GLV lattice determinant det == n verified on secp256k1 and BLS12-381")
