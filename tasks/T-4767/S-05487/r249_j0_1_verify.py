#!/usr/bin/env python3
"""Self-contained verifier for R249_j0.1: exact F_{p^12}^* final-exponentiation factorization on BLS12-381 & BN254."""

def main():
    # BLS12-381 prime
    u_bls = -0xD201000000010000
    p_bls = ((u_bls - 1) ** 2 * (u_bls ** 4 - u_bls ** 2 + 1)) // 3 + u_bls
    r_bls = u_bls ** 4 - u_bls ** 2 + 1
    # BN254 prime
    u_bn = 4965661367192848881
    p_bn = 36 * u_bn ** 4 + 36 * u_bn ** 3 + 24 * u_bn ** 2 + 6 * u_bn + 1
    r_bn = 36 * u_bn ** 4 + 36 * u_bn ** 3 + 18 * u_bn ** 2 + 6 * u_bn + 1

    for name, p, r in [("BLS12-381", p_bls, r_bls), ("BN254", p_bn, r_bn)]:
        easy = (p ** 6 - 1) * (p ** 2 + 1)
        hard = p ** 4 - p ** 2 + 1
        assert easy * hard == p ** 12 - 1
        assert hard % r == 0, f"{name}: r must divide Phi_12(p)"
        print(f"{name}: (p^6-1)*(p^2+1)*Phi_12(p) == p^12-1 AND r | Phi_12(p) VERIFIED")
    print("PASS: R249_j0.1 F_{p^12}^* final-exponentiation factorization verified on BLS12-381 and BN254.")

if __name__ == "__main__":
    main()
