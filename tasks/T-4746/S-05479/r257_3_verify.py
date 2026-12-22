#!/usr/bin/env python3
"""Self-contained verifier for R257.3: mod-p anomalous discrete-log extraction."""
import random

P = 1009

def main():
    rng = random.Random(202604353)
    for _ in range(100):
        uP = rng.randrange(1, P)
        k = rng.randrange(1, P)
        m = rng.randrange(-100, 100)
        uQ = k * uP + m * P
        uP_inv = pow(uP, -1, P)
        q = (uP_inv * uP - 1) // P
        assert uP_inv * uP == 1 + q * P
        assert uP_inv * uQ - k == (uP_inv * m + q * k) * P
        assert (uP_inv * uQ) % P == k
    print("ANOMALOUS_LOG_EXTRACT_CHECKS=100/100")
    print("PASS: R257.3 mod-p anomalous discrete-log extraction verified.")

if __name__ == "__main__":
    main()
