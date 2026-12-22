#!/usr/bin/env python3
"""Self-contained verifier for R252_j0.3: [omega] CM weights of j=0 division polynomials psi_3 & psi_4/(4y) on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
OMEGA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def main():
    assert pow(OMEGA, 3, P) == 1 and OMEGA != 1
    rng = random.Random(202604323)
    for _ in range(100):
        x = rng.randrange(1, P)
        wx = (OMEGA * x) % P
        psi3_x = (3 * x * (pow(x, 3, P) + 4 * B)) % P
        psi3_wx = (3 * wx * (pow(wx, 3, P) + 4 * B)) % P
        assert psi3_wx == (OMEGA * psi3_x) % P
        psi4_x = (pow(x, 6, P) + 20 * B * pow(x, 3, P) - 8 * B * B) % P
        psi4_wx = (pow(wx, 6, P) + 20 * B * pow(wx, 3, P) - 8 * B * B) % P
        assert psi4_wx == psi4_x
    print("DIVPOLY_CM_WEIGHTS=100/100")
    print("PASS: R252_j0.3 [omega] CM weights of j=0 division polynomials verified.")

if __name__ == "__main__":
    main()
