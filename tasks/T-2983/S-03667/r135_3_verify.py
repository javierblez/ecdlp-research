#!/usr/bin/env python3
def main():
    # Verify exact boundary: n=6 has 2^5=32 <= 36=6^2, whereas ALL n in [7..64] satisfy 2^(n-1) > n^2
    assert (1 << 5) <= 6 * 6
    for n in range(7, 65):
        g = 1 << (n - 1)
        assert g > n * n
    print("PASS: R135.3 verified exact super-quadratic GHS genus threshold (fails at n=6: 32<=36, holds for all n in [7..64])")

if __name__ == "__main__":
    main()
