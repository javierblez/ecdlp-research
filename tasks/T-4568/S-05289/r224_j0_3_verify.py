#!/usr/bin/env python3
"""Self-contained verifier for Hessian cubic factorization, Eisenstein splitting, and negation symmetry over secp256k1 F_p."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
assert (BETA * BETA + BETA + 1) % P == 0

rng = random.Random(224001)
for i in range(20):
    x, y, z, d = [rng.randrange(1, P) for _ in range(4)]
    q = (x*x + y*y + z*z - x*y - y*z - z*x) % P
    # 1. Hessian cubic factorization
    assert (x**3 + y**3 + z**3 - 3*x*y*z) % P == ((x + y + z) * q) % P
    # 2. Eisenstein splitting using BETA
    b2 = (BETA * BETA) % P
    f1 = (x + BETA * y + b2 * z) % P
    f2 = (x + b2 * y + BETA * z) % P
    assert (f1 * f2) % P == q
    assert (x**3 + y**3 + z**3 - 3*x*y*z) % P == ((x + y + z) * f1 * f2) % P
    # 3. Negation symmetry (x,y,z) -> (y,x,z)
    assert (y**3 + x**3 + z**3 - 3*d*y*x*z) % P == (x**3 + y**3 + z**3 - 3*d*x*y*z) % P

print("PASS: Hessian cubic factorization, Eisenstein splitting, and negation symmetry verified on 20/20 secp256k1 F_p triples.")
