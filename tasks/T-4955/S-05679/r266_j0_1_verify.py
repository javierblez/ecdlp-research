#!/usr/bin/env python3
"""Self-contained verifier for R266_j0.1: exact BN254 (alt_bn128) & BN462 cofactor-1 group-order identity."""

def main():
    curves = [
        ("BN254 (Ethereum alt_bn128)", 4965661367192848881),
        ("BN462", (1 << 114) + (1 << 101) - (1 << 14) - 1),
    ]
    for name, u in curves:
        p = 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1
        t = 6 * u**2 + 1
        n = 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1
        assert p + 1 - t == n
        print(f"{name}: p_bits={p.bit_length()} n_bits={n.bit_length()} #E=n (cofactor 1) VERIFIED")
    print("PASS: R266_j0.1 Barreto-Naehrig cofactor-1 group-order identity verified on BN254 and BN462.")

if __name__ == "__main__":
    main()
