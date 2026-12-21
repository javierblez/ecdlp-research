#!/usr/bin/env python3
"""Self-contained verifier for R182_j0.1: verifies psi_3(x) = 3*x*(x^3 + 4*b)
and CM equivariance psi_3(beta*x) == beta*psi_3(x) on 20 secp256k1 values plus
explicit 3-torsion point verification on y^2 = x^3 + 4 mod 19."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def psi3(b, x, mod):
    return (3 * pow(x, 4, mod) + 12 * b * x) % mod

for i in range(1, 21):
    x = (i * 0x123456789ABCDEF + 5) % P
    assert psi3(B, x, P) == (3 * x * (pow(x, 3, P) + 4 * B)) % P
    assert psi3(B, (BETA * x) % P, P) == (BETA * psi3(B, x, P)) % P

# Explicit 3-torsion point (0, 2) on y^2 = x^3 + 4 mod 19: check 3*(0, 2) = O
p = 19
def add19(U, V):
    if U is None: return V
    if V is None: return U
    x1, y1 = U; x2, y2 = V
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

T = (0, 2)
assert psi3(4, T[0], p) == 0
assert add19(add19(T, T), T) is None
print("PASS: j=0 3-division polynomial factorization, CM equivariance, and 3-torsion point verified.")
