#!/usr/bin/env python3
"""Self-contained verifier for R266_j0.3: exact Barreto-Naehrig embedding-degree-12 divisibility n(u) | Phi_12(p(u))."""

def main():
    for name, u in [("BN254", 4965661367192848881), ("BN462", (1 << 114) + (1 << 101) - (1 << 14) - 1)]:
        p = 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1
        n = 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1
        n_neg = 36 * u**4 - 36 * u**3 + 18 * u**2 - 6 * u + 1
        lhs = p**4 - p**2 + 1
        rhs = n * (n_neg + (p + 6 * u**2) * (p**2 + 36 * u**4 - 1))
        assert lhs == rhs and lhs % n == 0
        print(f"{name}: n(u) | Phi_12(p(u)) EXACT QUOTIENT VERIFIED")
    print("PASS: R266_j0.3 Barreto-Naehrig embedding-degree-12 divisibility verified.")

if __name__ == "__main__":
    main()
