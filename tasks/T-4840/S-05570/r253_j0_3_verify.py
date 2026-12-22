#!/usr/bin/env python3
"""Self-contained verifier for R253_j0.3: [omega] CM equivariance of Jacobian-Affine mixed addition on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
OMEGA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def jac_mixed_add(X1, Y1, Z1, x2, y2):
    H = (x2 * Z1 * Z1 - X1) % P
    Rc = (y2 * pow(Z1, 3, P) - Y1) % P
    X3 = (Rc * Rc - pow(H, 3, P) - 2 * X1 * H * H) % P
    Y3 = (Rc * (X1 * H * H - X3) - Y1 * pow(H, 3, P)) % P
    Z3 = (Z1 * H) % P
    return X3, Y3, Z3

def main():
    assert pow(OMEGA, 3, P) == 1 and OMEGA != 1
    rng = random.Random(202604333)
    pts = []
    while len(pts) < 60:
        x = rng.randrange(1, P)
        rhs = (pow(x, 3, P) + B) % P
        if pow(rhs, (P - 1) // 2, P) == 1:
            y = pow(rhs, (P + 1) // 4, P)
            pts.append((x, y))
    for i in range(0, 60, 2):
        x1, y1 = pts[i]
        x2, y2 = pts[i + 1]
        Z1 = rng.randrange(1, P)
        X1 = (x1 * Z1 * Z1) % P
        Y1 = (y1 * pow(Z1, 3, P)) % P
        X3, Y3, Z3 = jac_mixed_add(X1, Y1, Z1, x2, y2)
        X3w, Y3w, Z3w = jac_mixed_add((OMEGA * X1) % P, Y1, Z1, (OMEGA * x2) % P, y2)
        assert X3w == X3 and Y3w == Y3 and Z3w == (OMEGA * Z3) % P
        # Affine check: (X3w / Z3w^2, Y3w / Z3w^3) == (OMEGA * X3 / Z3^2, Y3 / Z3^3)
        assert (X3w * pow(Z3w * Z3w, -1, P)) % P == (OMEGA * X3 * pow(Z3 * Z3, -1, P)) % P
        assert (Y3w * pow(pow(Z3w, 3, P), -1, P)) % P == (Y3 * pow(pow(Z3, 3, P), -1, P)) % P
    print("JACOBIAN_MIXED_CM=30/30")
    print("PASS: R253_j0.3 [omega] CM equivariance of Jacobian-Affine mixed addition verified.")

if __name__ == "__main__":
    main()
