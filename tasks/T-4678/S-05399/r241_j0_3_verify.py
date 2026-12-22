#!/usr/bin/env python3
"""Self-contained verifier for Montgomery's simultaneous batch inversion on 20x100 = 2000 256-bit secp256k1 field elements."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def batch_inv(xs):
    n = len(xs)
    pref = [1] * n
    acc = 1
    for i, x in enumerate(xs):
        pref[i] = acc
        acc = (acc * x) % P
    inv_all = pow(acc, -1, P)
    out = [0] * n
    for i in range(n - 1, -1, -1):
        out[i] = (pref[i] * inv_all) % P
        inv_all = (inv_all * xs[i]) % P
    return out

rng = random.Random(241101)
for batch in range(20):
    xs = [rng.randrange(1, P) for _ in range(100)]
    invs = batch_inv(xs)
    for x, xi in zip(xs, invs):
        assert (x * xi) % P == 1

print("PASS: Montgomery simultaneous batch inversion verified on 20 batches x 100 = 2000 256-bit secp256k1 field elements.")
