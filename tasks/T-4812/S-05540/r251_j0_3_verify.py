#!/usr/bin/env python3
"""Self-contained verifier for R251_j0.3: [omega] CM weight-1 equivariance of j=0 Semaev f_3 on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
OMEGA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def f3_j0(x1, x2, x3, b, p):
    return ((x1 - x2)**2 * x3**2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 + (x1**2 * x2**2 - 4 * b * (x1 + x2))) % p

def main():
    assert pow(OMEGA, 3, P) == 1 and OMEGA != 1
    rng = random.Random(202604313)
    for _ in range(100):
        x1, x2, x3 = rng.randrange(1, P), rng.randrange(1, P), rng.randrange(1, P)
        lhs = f3_j0((OMEGA * x1) % P, (OMEGA * x2) % P, (OMEGA * x3) % P, B, P)
        rhs = (OMEGA * f3_j0(x1, x2, x3, B, P)) % P
        assert lhs == rhs
    print("SEMAEV_F3_CM_HOMOG=100/100")
    print("PASS: R251_j0.3 [omega] CM weight-1 equivariance of j=0 Semaev f_3 verified.")

if __name__ == "__main__":
    main()
