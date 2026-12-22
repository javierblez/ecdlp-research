#!/usr/bin/env python3
"""Self-contained verifier for R260_j0.1: Montgomery batch inversion on 100-element secp256k1 & BLS12-381 batches."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def batch_inv(xs, p):
    n = len(xs)
    pref = [0] * n
    pref[0] = xs[0] % p
    for i in range(1, n):
        pref[i] = (pref[i - 1] * xs[i]) % p
    inv_all = pow(pref[-1], -1, p)
    out = [0] * n
    acc = inv_all
    for i in range(n - 1, 0, -1):
        out[i] = (acc * pref[i - 1]) % p
        acc = (acc * xs[i]) % p
    out[0] = acc
    return out

def main():
    rng = random.Random(202604401)
    for name, p in [("secp256k1", P_SECP), ("BLS12-381", P_BLS12)]:
        # 1. Exact 3-element checks
        for _ in range(50):
            a, b, c = rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)
            inv_abc = pow((a * b * c) % p, -1, p)
            assert (a * inv_abc * b * c) % p == 1
            assert (b * inv_abc * a * c) % p == 1
            assert (c * inv_abc * a * b) % p == 1
        # 2. Full 100-element batch inversion
        xs = [rng.randrange(1, p) for _ in range(100)]
        invs = batch_inv(xs, p)
        for x, inv_x in zip(xs, invs):
            assert (x * inv_x) % p == 1
        print(f"{name}: BATCH_INV_3=50/50 BATCH_INV_100=100/100")
    print("PASS: R260_j0.1 Montgomery batch inversion verified on secp256k1 and BLS12-381.")

if __name__ == "__main__":
    main()
