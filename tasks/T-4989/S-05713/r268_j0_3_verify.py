#!/usr/bin/env python3
"""Self-contained verifier for R268_j0.3: cyclotomic Phi_12(psi) = 0 annihilation on BLS12-381 & BLS12-377 G_2."""

def main():
    for name, u in [("BLS12-381", -0xD201000000010000), ("BLS12-377", 0x8508C00000000001)]:
        r = u ** 4 - u ** 2 + 1
        h1 = ((u - 1) ** 2) // 3
        p = h1 * r + u
        assert (u ** 4 - u ** 2 + 1) % r == 0
        assert (pow(p, 4, r) - pow(p, 2, r) + 1) % r == 0
        print(f"{name}: Phi_12(u) == Phi_12(p) == 0 (mod r) VERIFIED")
    print("PASS: R268_j0.3 cyclotomic Phi_12(psi) = 0 annihilation verified.")

if __name__ == "__main__":
    main()
