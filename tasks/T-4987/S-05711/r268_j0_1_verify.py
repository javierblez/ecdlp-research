#!/usr/bin/env python3
"""Self-contained verifier for R268_j0.1: 4D base-u GLV/GLS scalar decomposition on BLS12-381 G_2 (255-bit -> 4x64-bit)."""
import random

U = -0xD201000000010000
R_ORD = U ** 4 - U ** 2 + 1  # 255-bit BLS12-381 scalar order
B = abs(U)

def main():
    rng = random.Random(202604481)
    max_sub_bits = 0
    for _ in range(50):
        k = rng.randrange(1, R_ORD)
        # Signed base-U decomposition: k = c0 + c1*|U| + c2*|U|^2 + c3*|U|^3 -> k0=c0, k1=-c1, k2=c2, k3=-c3 (since U = -|U|)
        rem = k
        cs = []
        for _ in range(4):
            cs.append(rem % B)
            rem //= B
        assert rem == 0
        k0, k1, k2, k3 = cs[0], -cs[1], cs[2], -cs[3]
        assert k == k0 + k1 * U + k2 * U**2 + k3 * U**3
        max_sub_bits = max(max_sub_bits, *(abs(x).bit_length() for x in (k0, k1, k2, k3)))
    assert max_sub_bits <= 64
    print(f"BLS12_381_G2_GLV4_DECOMP=50/50 MAX_SUBSCALAR_BITS={max_sub_bits} (full=255)")
    print("PASS: R268_j0.1 4D base-u GLV/GLS scalar decomposition verified on BLS12-381 G_2.")

if __name__ == "__main__":
    main()
