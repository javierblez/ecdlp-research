#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R103.2 (Babai coordinate & norm bound)."""
import json
import math
import random


def glv_short_basis(r, lam):
    r0, t0 = r, 0
    r1, t1 = lam % r, 1
    bound = math.isqrt(r)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    v1 = (r1, -t1)
    q = r0 // r1
    r2, t2 = r0 - q * r1, t0 - q * t1
    v2 = (r0, -t0) if r0 * r0 + t0 * t0 <= r2 * r2 + t2 * t2 else (r2, -t2)
    return v1, v2


def main():
    rng = random.Random(1032)
    # secp256k1 order r and GLV eigenvalue lam
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    assert (lam * lam + lam + 1) % r == 0
    v1, v2 = glv_short_basis(r, lam)
    det = v1[0] * v2[1] - v1[1] * v2[0]
    m1 = (abs(v1[0]) + abs(v2[0])) / 2.0
    m2 = (abs(v1[1]) + abs(v2[1])) / 2.0
    max_bits_k1 = 0
    max_bits_k2 = 0
    for _ in range(500):
        k = rng.randrange(1, r)
        # Exact integer rounding of k*v2_2 / det and -k*v1_2 / det
        b1 = (2 * k * v2[1] + det) // (2 * det) if det > 0 else (2 * k * v2[1] - det) // (2 * det)
        b2 = (2 * (-k * v1[1]) + det) // (2 * det) if det > 0 else (2 * (-k * v1[1]) - det) // (2 * det)
        k1 = k - b1 * v1[0] - b2 * v2[0]
        k2 = -b1 * v1[1] - b2 * v2[1]
        assert (k1 + lam * k2 - k) % r == 0
        assert abs(k1) <= m1 + 1e-6 and abs(k2) <= m2 + 1e-6
        max_bits_k1 = max(max_bits_k1, abs(k1).bit_length())
        max_bits_k2 = max(max_bits_k2, abs(k2).bit_length())

    print(json.dumps({
        "step": "R103.2",
        "curve": "secp256k1",
        "trials": 500,
        "max_bitlen_k1": max_bits_k1,
        "max_bitlen_k2": max_bits_k2,
        "full_scalar_bits": r.bit_length(),
        "all_babai_bounds_satisfied": True,
    }, indent=2))


if __name__ == "__main__":
    main()
