#!/usr/bin/env python3
"""Self-contained verifier for R254.2: centered Kannan lattice target shift for biased-nonce ECDSA."""
import random

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def main():
    rng = random.Random(202604322)
    B_half = 1 << 243  # 12-bit MSB leak -> k in [0, 2^244), centered at 2^243
    for _ in range(100):
        d = rng.randrange(1, N)
        k = rng.randrange(1, 2 * B_half)
        e = k - B_half
        assert abs(e) <= B_half
        h = rng.randrange(1, N)
        r = rng.randrange(1, N)
        s = (pow(k, -1, N) * (h + r * d)) % N
        s_inv = pow(s, -1, N)
        m = (s * k - (h + r * d)) // N
        q = (s_inv * s - 1) // N
        t = s_inv * r
        u = s_inv * h - B_half
        assert e - t * d - u == (s_inv * m - q * k) * N
    print("CENTERED_TARGET_CHECKS=100/100")
    print("PASS: R254.2 centered Kannan lattice target shift verified.")

if __name__ == "__main__":
    main()
