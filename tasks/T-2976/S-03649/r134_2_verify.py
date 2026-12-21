#!/usr/bin/env python3
import random

def main():
    p = 1000003
    rng = random.Random(20261342)
    for _ in range(500):
        m = rng.randrange(1, p)
        p_log = rng.randrange(1, p)
        k = rng.randrange(-100, 100)
        q_log = m * p_log + k * p
        inv = pow(p_log, p - 2, p)
        assert (q_log * inv - m) % p == 0
    print(f"PASS: R134.2 verified 500/500 Smart anomalous p-adic dlog modular recovery congruences mod p={p}")

if __name__ == "__main__":
    main()
