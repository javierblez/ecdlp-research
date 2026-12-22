#!/usr/bin/env python3
"""Self-contained verifier for R268_j0.2: Frobenius eigenvalue reduction p^j == u^j (mod r) on BLS12-381 & BLS12-377."""

def main():
    for name, u in [("BLS12-381", -0xD201000000010000), ("BLS12-377", 0x8508C00000000001)]:
        r = u ** 4 - u ** 2 + 1
        h1 = ((u - 1) ** 2) // 3
        p = h1 * r + u
        assert p - u == h1 * r
        for j in (1, 2, 3):
            assert pow(p, j, r) == pow(u % r, j, r)
        print(f"{name}: p^j == u^j (mod r) for j=1,2,3 VERIFIED")
    print("PASS: R268_j0.2 Frobenius eigenvalue reduction mod r verified on BLS12-381 and BLS12-377.")

if __name__ == "__main__":
    main()
