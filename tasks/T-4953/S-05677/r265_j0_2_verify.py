#!/usr/bin/env python3
"""Self-contained verifier for R265_j0.2: exact BLS12 Eisenstein CM norm polynomial identity on BLS12-381 & BLS12-377."""

def main():
    for name, u in [("BLS12-381", -0xD201000000010000), ("BLS12-377", 0x8508C00000000001)]:
        r = u ** 4 - u ** 2 + 1
        p = ((u - 1) ** 2 * r) // 3 + u
        t = u + 1
        y = ((u - 1) * (2 * u * u - 1)) // 3
        assert 12 * p == 3 * t * t + ((u - 1) * (2 * u * u - 1)) ** 2
        assert 4 * p == t * t + 3 * y * y
        print(f"{name}: 12*p = 3*t^2 + ((u-1)*(2u^2-1))^2 AND 4*p = t^2 + 3*y^2 VERIFIED")
    print("PASS: R265_j0.2 BLS12 Eisenstein CM norm polynomial identity verified.")

if __name__ == "__main__":
    main()
