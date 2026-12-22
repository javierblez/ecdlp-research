#!/usr/bin/env python3
"""Self-contained verifier for R267_j0.3: exact BLS24 embedding-degree-24 divisibility r | Phi_24(p)."""

def main():
    seeds = [
        ("BLS24-509-family", -(1 << 51) - (1 << 28) + (1 << 11) + 1),
        ("BLS24-315-family", -(1 << 32) + (1 << 22) + (1 << 11) + 2),
    ]
    for name, u in seeds:
        u = u - ((u - 1) % 3)
        r = u ** 8 - u ** 4 + 1
        h1 = ((u - 1) ** 2) // 3
        p = h1 * r + u
        lhs = p ** 8 - p ** 4 + 1
        rhs = (1 + h1 * (p + u) * (p * p + u * u) * (p ** 4 + u ** 4 - 1)) * r
        assert lhs == rhs and lhs % r == 0
        print(f"{name}: r | Phi_24(p) EXACT QUOTIENT VERIFIED")
    print("PASS: R267_j0.3 BLS24 embedding-degree-24 divisibility verified.")

if __name__ == "__main__":
    main()
