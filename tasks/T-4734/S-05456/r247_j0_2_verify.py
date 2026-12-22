#!/usr/bin/env python3
"""Self-contained verifier for R247_j0.2: exact cyclotomic Phi_6(p) CM norm identity on BLS12-381, BN254, and secp256k1."""
import math

def check_phi6(name, p, t):
    y = math.isqrt((4 * p - t * t) // 3)
    assert 4 * p == t * t + 3 * y * y
    lhs = 16 * (p * p - p + 1)
    rhs = (t * t + 3 * y * y - 2) ** 2 + 12
    assert lhs == rhs
    print(f"{name}: 16*Phi_6(p) = (t^2+3y^2-2)^2 + 12 VERIFIED")

def main():
    u_bls = -0xD201000000010000
    p_bls = ((u_bls - 1) ** 2 * (u_bls ** 4 - u_bls ** 2 + 1)) // 3 + u_bls
    check_phi6("BLS12-381", p_bls, u_bls + 1)
    u_bn = 4965661367192848881
    p_bn = 36 * u_bn ** 4 + 36 * u_bn ** 3 + 24 * u_bn ** 2 + 6 * u_bn + 1
    check_phi6("BN254", p_bn, 6 * u_bn ** 2 + 1)
    p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    check_phi6("secp256k1", p_secp, p_secp + 1 - n_secp)
    print("PASS: R247_j0.2 cyclotomic Phi_6(p) CM norm identity verified.")

if __name__ == "__main__":
    main()
