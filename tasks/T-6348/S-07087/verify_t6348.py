#!/usr/bin/env python3
"""Check that BLS24-315 has embedding degree exactly 24."""

Z = -3218079743
P = 0x4C23A02B586D650D3F7498BE97C5EAFDEC1D01AA27A1AE0421EE5DA52BDE5026FE802FF40300001
R = 0x196DEAC24A9DA12B25FC7EC9CF927A98C8C480ECE644E36419D0C5FD00C00001


def bls_r(z):
    return z**8 - z**4 + 1


def bls_p(z):
    num = (z - 1) ** 2 * bls_r(z) + 3 * z
    if num % 3:
        raise SystemExit("BLS24 prime numerator is not divisible by 3")
    return num // 3


def main():
    if bls_p(Z) != P or bls_r(Z) != R:
        raise SystemExit("BLS24-315 parameters do not match the published polynomials")
    phi = P**8 - P**4 + 1
    if phi % R != 0:
        raise SystemExit("r does not divide Phi_24(p)")
    divides = [((pow(P, k, R) - 1) % R == 0) for k in range(1, 25)]
    if divides[23] is not True:
        raise SystemExit("r does not divide p^24 - 1")
    if any(divides[:23]):
        raise SystemExit("embedding degree is smaller than 24")
    print('{"ok": true, "embedding_degree": 24, "divides": true}')


if __name__ == "__main__":
    main()
