#!/usr/bin/env python3
"""Self-contained verifier for R251_j0.2: full S_3 permutation symmetry of j=0 Semaev f_3 on secp256k1 & BLS12-381."""
import itertools, random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def f3_j0(x1, x2, x3, b, p):
    return ((x1 - x2)**2 * x3**2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 + (x1**2 * x2**2 - 4 * b * (x1 + x2))) % p

def main():
    rng = random.Random(202604312)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        for _ in range(50):
            xs = [rng.randrange(1, p) for _ in range(3)]
            ref = f3_j0(xs[0], xs[1], xs[2], b, p)
            for perm in itertools.permutations(xs):
                assert f3_j0(perm[0], perm[1], perm[2], b, p) == ref
        print(f"{name}: SEMAEV_F3_S3_SYMMETRY=50/50 (all 6 permutations)")
    print("PASS: R251_j0.2 full S_3 permutation symmetry of j=0 Semaev f_3 verified.")

if __name__ == "__main__":
    main()
