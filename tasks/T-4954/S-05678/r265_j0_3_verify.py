#!/usr/bin/env python3
"""Self-contained verifier for R265_j0.3: exact BLS12 embedding-degree-12 divisibility r | Phi_12(p)."""

def main():
    for name, u in [("BLS12-381", -0xD201000000010000), ("BLS12-377", 0x8508C00000000001)]:
        r = u ** 4 - u ** 2 + 1
        h1 = ((u - 1) ** 2) // 3
        p = h1 * r + u
        lhs = p ** 4 - p ** 2 + 1
        rhs = (1 + h1 * (p + u) * (p * p + u * u - 1)) * r
        assert lhs == rhs and lhs % r == 0
        print(f"{name}: r | Phi_12(p) EXACT QUOTIENT VERIFIED")
    print("PASS: R265_j0.3 BLS12 embedding-degree-12 divisibility verified.")

if __name__ == "__main__":
    main()
