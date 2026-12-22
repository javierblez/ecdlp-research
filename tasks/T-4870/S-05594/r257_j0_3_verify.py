#!/usr/bin/env python3
"""Self-contained verifier for R257_j0.3: [omega] cube-root automorphism invariance on Hessian cubic over secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
OMEGA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def main():
    assert pow(OMEGA, 3, P) == 1 and OMEGA != 1
    rng = random.Random(202604373)
    for _ in range(100):
        X, Y, Z, d = [rng.randrange(1, P) for _ in range(4)]
        ref = (pow(X, 3, P) + pow(Y, 3, P) + d * pow(Z, 3, P)) % P
        assert (pow(OMEGA * X, 3, P) + pow(Y, 3, P) + d * pow(Z, 3, P)) % P == ref
        assert (pow(X, 3, P) + pow(Y, 3, P) + d * pow(OMEGA * Z, 3, P)) % P == ref
    print("HESSIAN_CM_OMEGA_INV=100/100")
    print("PASS: R257_j0.3 [omega] cube-root automorphism invariance on Hessian cubic verified.")

if __name__ == "__main__":
    main()
