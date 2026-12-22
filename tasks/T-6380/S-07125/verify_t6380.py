#!/usr/bin/env python3
"""Check BLS48 embedding degree exactly 48 on 51 seeds."""

# Published sparse seed, then 50 further seeds congruent to 1 modulo 3.
SEEDS = [
    4294704112,
    4, 7, 10, 13, 16, 19, 22, 25, 28, 31,
    34, 37, 40, 43, 46, 49, 52, 55, 58, 61,
    64, 67, 70, 73, 76, 79, 82, 85, 88, 91,
    94, 97, 100, 103, 106, 109, 112, 115, 118, 121,
    124, 127, 130, 133, 136, 139, 142, 145, 148, 151,
]


def bls_r(z):
    return z**16 - z**8 + 1


def bls_p(z):
    num = (z - 1) ** 2 * bls_r(z) + 3 * z
    if num % 3:
        raise SystemExit("BLS48 prime numerator is not divisible by 3")
    return num // 3


def embedding_degree(p, r):
    if r <= 1 or p % r == 0:
        return None
    for k in range(1, 49):
        if pow(p, k, r) == 1:
            return k
    return None


def main():
    if len(SEEDS) != 51 or len(set(SEEDS)) != 51:
        raise SystemExit("expected 51 distinct seeds")
    for z in SEEDS:
        if z % 3 != 1:
            raise SystemExit("seed is not congruent to 1 modulo 3")
        p = bls_p(z)
        r = bls_r(z)
        phi = p**16 - p**8 + 1
        if phi % r != 0:
            raise SystemExit("r does not divide Phi_48(p)")
        if embedding_degree(p, r) != 48:
            raise SystemExit("embedding degree is not exactly 48")
    print('{"ok": true, "seeds": 51, "embedding_degree": 48, "divides": true}')


if __name__ == "__main__":
    main()
