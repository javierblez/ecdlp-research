#!/usr/bin/env python3
"""Self-contained verifier for R247_j0.3: embedding-degree-6 divisibility r | Phi_6(p) on k=6 j=0 pairing-friendly curves."""

def main():
    checked = 0
    for x in range(4, 200, 3):
        assert (x - 1) % 3 == 0
        r = x * x - x + 1
        t = x + 1
        p = ((x - 1) ** 2 * r) // 3 + x
        assert (p + 1 - t) % r == 0
        c = (p + 1 - t) // r
        assert (t * t - 3 * t + 3) == r
        d = 1
        lhs = p * p - p + 1
        rhs = (c * (p + t - 2) + d) * r
        assert lhs == rhs and lhs % r == 0
        checked += 1
    # 20 large 128-bit k=6 j=0 parameters (2^64 = 1 mod 3, so x = 2^64 + 3*j satisfies 3 | (x - 1))
    for j in range(1, 21):
        x = (1 << 64) + 3 * j
        assert (x - 1) % 3 == 0
        r = x * x - x + 1
        t = x + 1
        p = ((x - 1) ** 2 * r) // 3 + x
        c = (p + 1 - t) // r
        assert p * p - p + 1 == (c * (p + t - 2) + 1) * r
        checked += 1
    print(f"EMBED_DEG6_J0_CURVES_VERIFIED={checked}")
    print("PASS: R247_j0.3 embedding-degree-6 divisibility r | Phi_6(p) verified.")

if __name__ == "__main__":
    main()
