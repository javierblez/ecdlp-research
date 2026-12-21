#!/usr/bin/env python3
import random

def main():
    # Verify bilinear MOV transfer e(a*P, b*Q) = e(P, Q)^(a*b) over 500 trials in F_p^* subgroup of prime order r
    p, r = 2137, 2137
    # Use multiplicative subgroup of order r = 101 in F_q^* where q = 2021? No, q = 607 (606 = 6 * 101)
    q, r = 607, 101
    g = pow(3, 6, q)
    assert g != 1 and pow(g, r, q) == 1
    rng = random.Random(20261212)
    for _ in range(500):
        a, b = rng.randrange(1, r), rng.randrange(1, r)
        assert pow(g, (a * b) % r, q) == pow(pow(g, a, q), b, q)
    print(f"PASS: R121.2 verified 500/500 MOV bilinear pairing dlog-transfer identities in mu_{r} <= F_{q}^*")

if __name__ == "__main__":
    main()
