#!/usr/bin/env python3
"""Self-contained verifier for R266_j0.2: exact Barreto-Naehrig Eisenstein CM norm on BN254 & BN462."""

def main():
    for name, u in [("BN254", 4965661367192848881), ("BN462", (1 << 114) + (1 << 101) - (1 << 14) - 1)]:
        p = 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1
        t = 6 * u**2 + 1
        y = 6 * u**2 + 4 * u + 1
        assert 4 * p == t * t + 3 * y * y
        print(f"{name}: 4*p = t^2 + 3*y^2 VERIFIED")
    print("PASS: R266_j0.2 Barreto-Naehrig Eisenstein CM norm polynomial identity verified.")

if __name__ == "__main__":
    main()
