#!/usr/bin/env python3
"""Self-contained verifier for R201_j0.3: verifies (a + b*lam)*(a + b*lam^2) == a^2 - a*b + b^2 (mod n)
for the secp256k1 GLV endomorphism eigenvalue lambda on 20/20 pairs."""

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
assert (LAM * LAM + LAM + 1) % N == 0

for i in range(1, 21):
    a = i * 101 - 37
    b = i * 73 + 19
    lhs = ((a + b * LAM) * (a + b * LAM * LAM)) % N
    rhs = (a * a - a * b + b * b) % N
    assert lhs == rhs

print("PASS: Eisenstein conjugate norm identity verified mod secp256k1 n on 20/20 pairs.")
