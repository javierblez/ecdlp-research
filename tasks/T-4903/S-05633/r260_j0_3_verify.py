#!/usr/bin/env python3
"""Self-contained verifier for R260_j0.3: exact 3*(k-1) multiplication count of Montgomery batch inversion."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def batch_inv_counted(xs, p):
    n = len(xs)
    muls = 0
    pref = [0] * n
    pref[0] = xs[0] % p
    for i in range(1, n):
        pref[i] = (pref[i - 1] * xs[i]) % p
        muls += 1
    inv_all = pow(pref[-1], -1, p)
    out = [0] * n
    acc = inv_all
    for i in range(n - 1, 0, -1):
        out[i] = (acc * pref[i - 1]) % p
        acc = (acc * xs[i]) % p
        muls += 2
    out[0] = acc
    return out, muls

def main():
    rng = random.Random(202604403)
    for k in range(2, 201):
        xs = [rng.randrange(1, P) for _ in range(k)]
        invs, muls = batch_inv_counted(xs, P)
        assert muls == 3 * (k - 1)
        assert (xs[0] * invs[0]) % P == 1 and (xs[-1] * invs[-1]) % P == 1
    print("BATCH_INV_COST_VERIFIED=199/199 (k=2..200, exact 3*(k-1) muls)")
    print("PASS: R260_j0.3 exact 3M-per-element incremental multiplication cost verified.")

if __name__ == "__main__":
    main()
