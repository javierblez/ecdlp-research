#!/usr/bin/env python3
"""R98.1 pure-Python stdlib verifier: n-element Montgomery batch inversion exactness."""
import json, random

def batch_inv(xs, p):
    n = len(xs)
    pref = [1] * n
    pref[0] = xs[0] % p
    for i in range(1, n):
        pref[i] = (pref[i - 1] * xs[i]) % p
    inv_all = pow(pref[-1], -1, p)
    res = [0] * n
    for i in range(n - 1, 0, -1):
        res[i] = (inv_all * pref[i - 1]) % p
        inv_all = (inv_all * xs[i]) % p
    res[0] = inv_all
    return res

def main():
    rng = random.Random(9801)
    p = (1 << 61) - 1
    xs = [rng.randrange(1, p) for _ in range(64)]
    invs = batch_inv(xs, p)
    for x, xi in zip(xs, invs):
        assert (x * xi) % p == 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R98.1", "batch_size": 64, "exact_invs": 64, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
