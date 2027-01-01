#!/usr/bin/env python3
"""Deterministic arithmetic spot-check for ECDLP.R1030.H1.

This is an independent supplementary check of the polynomial identities in
reductions/R1030.lean. It uses only Python integers and no external packages.
"""


def w3(z, b):
    return z**3 + b * z**9 + 3 * b**2 * z**15


def check_phi_roots():
    # Pairs (p, beta) with beta^2 + beta + 1 == 0 (mod p), p prime, p == 1 (mod 3).
    roots = [(7, 2), (7, 4), (13, 3), (13, 9), (19, 7), (19, 11), (31, 5), (37, 10)]
    count = 0
    for p, beta in roots:
        assert (beta * beta + beta + 1) % p == 0
        assert (beta**3 - 1) % p == 0
        for z in range(-3, 4):
            for b in range(-2, 3):
                assert (w3(beta * z, b) - w3(z, b)) % p == 0
                assert w3(-z, b) == -w3(z, b)
                count += 1
    return count


def check_residual():
    count = 0
    for z in range(-2, 3):
        for b in range(-2, 3):
            lhs = z**3 + b * w3(z, b) ** 3 - w3(z, b)
            rhs = (
                b**3
                * z**21
                * (12 + 19 * b * z**6 + 36 * b**2 * z**12 + 27 * b**3 * z**18 + 27 * b**4 * z**24)
            )
            assert lhs == rhs, (z, b, lhs, rhs)
            count += 1
    return count


def main():
    n_phi = check_phi_roots()
    n_res = check_residual()
    import json
    print(json.dumps({"ok": True, "phi_and_oddness_cases": n_phi, "residual_cases": n_res}))


if __name__ == "__main__":
    main()
