#!/usr/bin/env python3
"""T-7482 (J0-PseudoMersenne.1) pure-stdlib verifier.

Two-step Crandall folding for p = 2^k - c:
  x = a*b = q1*B + r1,  y = q1*c + r1 = q2*B + r2,  z = q2*c + r2.
The folds use only shifts, masks, multiplication by c, and additions.
Since c^2 < B and c^2 + 2c < B, one has 0 <= z < 2B and z < 2p, so a
single conditional subtraction z -= p if z >= p yields z = (a*b) mod p.
No division or general remainder is used in the reduction.

The deterministic test set includes secp256k1 (p = 2^256 - (2^32+977))
and 15 generated pseudo-Mersenne primes p = 2^k - c with 32 <= k <= 256.
For each modulus, 5000 products are checked, including explicit edge cases
at (p-1)^2, (p-1)(p-2), (p-2)^2 and boundaries 0, 1, p-1.
"""

import json
import random
import time

# Generated pseudo-Mersenne primes p = 2^k - c (k, c), all c^2 << 2^k.
PSEUDO_MERSENNE = [
    (32, 5),
    (40, 87),
    (56, 5),
    (64, 59),
    (72, 93),
    (80, 65),
    (96, 17),
    (112, 75),
    (128, 159),
    (144, 83),
    (160, 47),
    (176, 233),
    (192, 237),
    (224, 63),
    (256, 189),
]

SECP256K1_K = 256
SECP256K1_C = (1 << 32) + 977  # p = 2^256 - 2^32 - 977

SMALL_PRIMES = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
    139, 149, 151, 157, 163, 167, 173,
]


def strong_probable_prime(n, bases=SMALL_PRIMES):
    if n < 2:
        return False
    for q in bases:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def crandall_two_fold(a, b, p, k, c):
    """Division-free two-fold Crandall reduction of a*b mod p=2^k-c."""
    B = 1 << k
    mask = B - 1
    x = a * b
    q1 = x >> k
    r1 = x & mask
    y = q1 * c + r1
    q2 = y >> k
    r2 = y & mask
    z = q2 * c + r2
    # Proven 0 <= z < 2p for every accepted modulus, so one subtraction suffices.
    if z >= p:
        z -= p
    return z


def main():
    start = time.time()
    moduli = [(k, c) for (k, c) in PSEUDO_MERSENNE]
    moduli.append((SECP256K1_K, SECP256K1_C))
    moduli.sort()

    per_modulus = 5000
    total = 0
    max_ratio = 0.0
    all_exact = True
    all_bounded = True
    all_prime_like = True
    rows = []

    for idx, (k, c) in enumerate(moduli):
        B = 1 << k
        p = B - c
        assert 32 <= k <= 256
        assert c > 0 and c * c < B and c * c + 2 * c < B
        prime_ok = strong_probable_prime(p)
        all_prime_like = all_prime_like and prime_ok

        rng = random.Random(0xE0C1D7482 + 1009 * k + 37 * c)
        edge_pairs = [
            (p - 1, p - 1),
            (p - 1, p - 2),
            (p - 2, p - 2),
            (p - 1, 1),
            (1, p - 1),
            (0, p - 1),
            (p - 1, 0),
            ((p - 1) // 2, p - 1),
            (p - c, p - c),
            (c, p - c),
        ]
        pairs = edge_pairs[:]
        # Rejection sampling keeps operands in [0, p-1] without using %.
        while len(pairs) < per_modulus:
            a = rng.getrandbits(k + 1)
            b = rng.getrandbits(k + 1)
            if a < p and b < p:
                pairs.append((a, b))

        worst = 0
        for a, b in pairs:
            z = crandall_two_fold(a, b, p, k, c)
            expected = (a * b) % p
            # Direct check of the fold bound: z before subtraction is < 2p
            # is implied by the final result range and the single subtraction;
            # separately verify final range and exactness.
            if z != expected:
                all_exact = False
                raise AssertionError("mismatch", k, c, a, b, z, expected)
            if not (0 <= z < p):
                all_bounded = False
                raise AssertionError("range", k, c, a, b, z)
            # raw two-fold value for bound/ratio reporting
            x = a * b
            q1, r1 = x >> k, x & ((1 << k) - 1)
            y = q1 * c + r1
            q2, r2 = y >> k, y & ((1 << k) - 1)
            raw = q2 * c + r2
            if raw >= 2 * p:
                all_bounded = False
                raise AssertionError("raw bound", k, c, a, b, raw, p)
            if raw > worst:
                worst = raw
            total += 1

        ratio = worst / p
        max_ratio = max(max_ratio, ratio)
        rows.append((k, c, p.bit_length(), prime_ok, worst, ratio))

    elapsed = time.time() - start
    if not (all_exact and all_bounded and all_prime_like):
        raise SystemExit("verification failed")

    for k, c, bits, prime_ok, worst, ratio in rows:
        print(
            f"k={k:3d} c={c} bits={bits:3d} spp={prime_ok} "
            f"max_raw_over_p={ratio:.6f}"
        )
    print(
        f"summary: moduli={len(moduli)} per_modulus={per_modulus} "
        f"total_products={total} all_exact={all_exact} "
        f"max_raw_over_p={max_ratio:.6f} elapsed_s={elapsed:.3f}"
    )
    print(json.dumps({"ok": True}))


if __name__ == "__main__":
    main()
