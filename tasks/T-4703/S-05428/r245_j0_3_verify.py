#!/usr/bin/env python3
"""Self-contained verifier for R245_j0.3: [omega] CM equivariance of j=0 Velu 3-isogeny on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
# secp256k1 GLV cube root of unity beta (omega^3 = 1 mod P, omega != 1)
OMEGA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def main():
    assert pow(OMEGA, 3, P) == 1 and OMEGA != 1
    rng = random.Random(202604253)
    checked = 0
    while checked < 50:
        x = rng.randrange(1, P)
        rhs = (pow(x, 3, P) + B) % P
        if pow(rhs, (P - 1) // 2, P) != 1:
            continue
        y = pow(rhs, (P + 1) // 4, P)
        wx = (OMEGA * x) % P
        # Cleared-denominator checks
        assert (pow(wx, 3, P) + 4 * B) % P == (pow(x, 3, P) + 4 * B) % P
        assert (y * (pow(wx, 3, P) - 8 * B)) % P == (y * (pow(x, 3, P) - 8 * B)) % P
        assert (OMEGA * pow(wx, 2, P)) % P == pow(x, 2, P)
        # Affine phi([omega]P) == [omega]phi(P)
        X = ((pow(x, 3, P) + 4 * B) * pow(x, -2, P)) % P
        Y = (y * (pow(x, 3, P) - 8 * B) * pow(x, -3, P)) % P
        Xw = ((pow(wx, 3, P) + 4 * B) * pow(wx, -2, P)) % P
        Yw = (y * (pow(wx, 3, P) - 8 * B) * pow(wx, -3, P)) % P
        assert Xw == (OMEGA * X) % P and Yw == Y
        checked += 1
    print(f"CM_EQUIVARIANCE_CHECKS={checked}/50")
    print("PASS: R245_j0.3 [omega] CM equivariance of j=0 3-isogeny verified.")

if __name__ == "__main__":
    main()
