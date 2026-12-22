#!/usr/bin/env python3
"""Self-contained verifier for R267_j0.2: exact BLS24 Eisenstein CM norm polynomial identity."""

def main():
    seeds = [
        ("BLS24-509-family", -(1 << 51) - (1 << 28) + (1 << 11) + 1),
        ("BLS24-315-family", -(1 << 32) + (1 << 22) + (1 << 11) + 2),
    ]
    for name, u in seeds:
        u = u - ((u - 1) % 3)
        r = u ** 8 - u ** 4 + 1
        p = ((u - 1) ** 2 * r) // 3 + u
        t = u + 1
        y = ((u - 1) * (2 * u ** 4 - 1)) // 3
        assert 12 * p == 3 * t * t + ((u - 1) * (2 * u ** 4 - 1)) ** 2
        assert 4 * p == t * t + 3 * y * y
        print(f"{name}: 12*p = 3*t^2 + ((u-1)*(2u^4-1))^2 VERIFIED")
    print("PASS: R267_j0.2 BLS24 Eisenstein CM norm polynomial identity verified.")

if __name__ == "__main__":
    main()
