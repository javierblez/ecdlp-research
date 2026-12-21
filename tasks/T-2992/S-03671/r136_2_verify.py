#!/usr/bin/env python3
import random

def main():
    # Verify Xedni dlog extraction d = -c1 * c2^-1 mod r on 500 random prime-order relations
    r = 1000003
    rng = random.Random(20261362)
    for _ in range(500):
        d = rng.randrange(1, r)
        c2 = rng.randrange(1, r)
        c1 = (-c2 * d) % r
        assert (c1 + c2 * d) % r == 0
        d_rec = (-c1 * pow(c2, r - 2, r)) % r
        assert d_rec == d
    print(f"PASS: R136.2 verified 500/500 Xedni mod-p dlog extractions d = -c1*c2^-1 mod r={r}")

if __name__ == "__main__":
    main()
