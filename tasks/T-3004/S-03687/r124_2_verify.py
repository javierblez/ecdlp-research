#!/usr/bin/env python3
import random

def main():
    p, b = 2053, 2
    w = next(pow(g, (p-1)//3, p) for g in range(2, p) if pow(g, (p-1)//3, p) != 1)
    rng = random.Random(20261242)
    for _ in range(500):
        x = rng.randrange(p)
        psi3 = (3 * pow(x, 4, p) + 12 * b * x) % p
        psi3_wx = (3 * pow((w * x) % p, 4, p) + 12 * b * ((w * x) % p)) % p
        assert psi3_wx == (w * psi3) % p
    print(f"PASS: R124.2 verified mu_3 CM equivariance psi_3(w*x) = w*psi_3(x) (w={w}) on 500 points mod p={p}")

if __name__ == "__main__":
    main()
