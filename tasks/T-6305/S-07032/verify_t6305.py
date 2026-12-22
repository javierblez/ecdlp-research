#!/usr/bin/env python3
"""Check the BN254 embedding degree and the cyclotomic factorization."""

U = 4965661367192848881
P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
R = 21888242871839275222246405745257275088548364400416034343698204186575808495617


def bn_p(u):
    return 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1


def bn_r(u):
    return 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1


def main():
    if bn_p(U) != P or bn_r(U) != R:
        raise SystemExit("BN254 parameters do not match the published polynomials")
    x = 6 * U * U
    phi12 = x**4 - x**2 + 1
    if phi12 != bn_r(U) * bn_r(-U):
        raise SystemExit("Phi_12(6 u^2) != r(u) r(-u)")
    divides = []
    for k in range(1, 13):
        divides.append((pow(P, k, R) - 1) % R == 0)
    if divides[11] is not True:
        raise SystemExit("r does not divide p^12 - 1")
    if any(divides[:11]):
        raise SystemExit("embedding degree is smaller than 12")
    print('{"ok": true, "embedding_degree": 12, "divides": true}')


if __name__ == "__main__":
    main()
