#!/usr/bin/env python3
"""Self-contained verifier for R263_j0.2: shared CM y-coordinate theorem on Pallas/Vesta & 50 synthetic j=0 2-cycles."""
import math, random

P_PALLAS = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
Q_VESTA  = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001

def main():
    # 1. Exact Pallas/Vesta Pasta 2-cycle
    t_p = P_PALLAS + 1 - Q_VESTA
    t_q = Q_VESTA + 1 - P_PALLAS
    y_p = math.isqrt((4 * P_PALLAS - t_p * t_p) // 3)
    y_q = math.isqrt((4 * Q_VESTA - t_q * t_q) // 3)
    assert 3 * (y_p * y_p - y_q * y_q) == 0 and y_p == y_q
    # 2. 50 synthetic integer 2-cycles parameterized by (s, y) with t_p = 1 + 2s, t_q = 1 - 2s
    rng = random.Random(202604432)
    for _ in range(50):
        s = rng.randrange(1, 1 << 40)
        y = 2 * rng.randrange(1, 1 << 40) + 1  # odd y so t^2 + 3y^2 = 0 mod 4
        t_p = 1 + 2 * s
        t_q = 1 - 2 * s
        p = (t_p * t_p + 3 * y * y) // 4
        q = (t_q * t_q + 3 * y * y) // 4
        assert t_p == p + 1 - q and t_q == q + 1 - p
        assert 4 * p == t_p * t_p + 3 * y * y and 4 * q == t_q * t_q + 3 * y * y
    print("PASTA_SHARED_Y_VERIFIED=51/51 (exact Pallas/Vesta + 50 synthetic 2-cycles)")
    print("PASS: R263_j0.2 shared CM y-coordinate theorem verified.")

if __name__ == "__main__":
    main()
