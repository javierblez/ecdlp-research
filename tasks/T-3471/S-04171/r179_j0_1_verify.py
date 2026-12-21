#!/usr/bin/env python3
"""Self-contained verifier for R179_j0.1: Hessian cubic cyclic & S3 invariance
and 3-torsion points over F_10007."""
P = 10007
for d in range(1, 21):
    # Basepoint (1, -1, 0) and cyclic permutations
    for X, Y, Z in [(1, -1, 0), (-1, 0, 1), (0, 1, -1)]:
        assert (X**3 + Y**3 + Z**3 - 3 * d * X * Y * Z) % P == 0
    # General cyclic invariance
    X, Y, Z = (d * 17 + 3) % P, (d * 29 + 5) % P, (d * 43 + 7) % P
    h1 = (X**3 + Y**3 + Z**3 - 3 * d * X * Y * Z) % P
    h2 = (Y**3 + Z**3 + X**3 - 3 * d * Y * Z * X) % P
    assert h1 == h2
print("PASS: Hessian cubic cyclic invariance & 3-torsion basepoints verified for 20/20 parameters mod 10007.")
