#!/usr/bin/env python3
"""Self-contained verifier for R248_j0.3: projective [omega] CM equivariance of RCB j=0 doubling on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
OMEGA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def rcb_dbl(X, Y, Z):
    X3 = (2 * X * Y * (Y * Y - 9 * B * Z * Z)) % P
    Y3 = (pow(Y, 4, P) + 18 * B * Y * Y * Z * Z - 27 * B * B * pow(Z, 4, P)) % P
    Z3 = (8 * pow(Y, 3, P) * Z) % P
    return X3, Y3, Z3

def main():
    assert pow(OMEGA, 3, P) == 1 and OMEGA != 1
    rng = random.Random(202604283)
    checked = 0
    while checked < 50:
        x = rng.randrange(1, P)
        rhs = (pow(x, 3, P) + B) % P
        if pow(rhs, (P - 1) // 2, P) != 1:
            continue
        y = pow(rhs, (P + 1) // 4, P)
        Z = rng.randrange(1, P)
        X, Y = (x * Z) % P, (y * Z) % P
        X3, Y3, Z3 = rcb_dbl(X, Y, Z)
        Xw3, Yw3, Zw3 = rcb_dbl((OMEGA * X) % P, Y, Z)
        assert Xw3 == (OMEGA * X3) % P and Yw3 == Y3 and Zw3 == Z3
        checked += 1
    print(f"RCB_CM_EQUIVARIANCE_CHECKS={checked}/50")
    print("PASS: R248_j0.3 projective [omega] CM equivariance of RCB doubling verified.")

if __name__ == "__main__":
    main()
