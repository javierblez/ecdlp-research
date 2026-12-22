#!/usr/bin/env python3
"""Check that BLS12-381 has embedding degree exactly 12."""

Z = -0xD201000000010000
P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001


def bls_p(z):
    r = z**4 - z**2 + 1
    num = (z - 1) ** 2 * r + 3 * z
    if num % 3:
        raise SystemExit("BLS12 prime numerator is not divisible by 3")
    return num // 3


def bls_r(z):
    return z**4 - z**2 + 1


def main():
    if bls_p(Z) != P or bls_r(Z) != R:
        raise SystemExit("BLS12-381 parameters do not match the published polynomials")
    phi = P**4 - P**2 + 1
    if phi % R != 0:
        raise SystemExit("r does not divide Phi_12(p)")
    divides = [((pow(P, k, R) - 1) % R == 0) for k in range(1, 13)]
    if divides[11] is not True:
        raise SystemExit("r does not divide p^12 - 1")
    if any(divides[:11]):
        raise SystemExit("embedding degree is smaller than 12")
    print('{"ok": true, "embedding_degree": 12, "divides": true}')


if __name__ == "__main__":
    main()
