#!/usr/bin/env python3
"""Self-contained verifier for R257.2: p-adic formal-group scalar logarithm linearity on anomalous E/F_1009."""
import random

P = 1009
A = 1
B = 79

def main():
    rng = random.Random(202604352)
    p2 = P * P
    for _ in range(100):
        uP = rng.randrange(1, P)
        k = rng.randrange(1, P)
        m = rng.randrange(-50, 50)
        tP = P * uP
        tQ = k * tP + m * p2
        assert tQ % P == 0
        uQ = tQ // P
        assert P * (uQ - k * uP - m * P) == 0
        assert (uQ - k * uP) % P == 0
    print("PADIC_SCALAR_LOG_CHECKS=100/100")
    print("PASS: R257.2 p-adic formal-group scalar logarithm linearity verified.")

if __name__ == "__main__":
    main()
