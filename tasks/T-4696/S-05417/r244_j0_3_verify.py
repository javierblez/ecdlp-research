#!/usr/bin/env python3
"""Self-contained verifier for RFC 9380 secp256k1 3-isogenous curve SWU hash-to-curve map (g(X2) = t^3*g(X1))."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
# RFC 9380 Appendix E.2 secp256k1 3-isogenous curve E': y^2 = x^3 + A'*x + B'
A = 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
B = 1771
Z = (-11) % P
assert pow(Z, (P - 1) // 2, P) == P - 1  # Z is a quadratic non-residue mod P

def g(x):
    return (pow(x, 3, P) + A * x + B) % P

rng = random.Random(244101)
for i in range(20):
    u = rng.randrange(2, P)
    t = (Z * u * u) % P
    if (t * t + t) % P == 0:
        continue
    X1 = ((-B) * pow(A, -1, P) * (1 + pow((t * t + t) % P, -1, P))) % P
    X2 = (t * X1) % P
    g1, g2 = g(X1), g(X2)
    # 1. Exact SWU identity g(X2) == t^3 * g(X1)
    assert g2 == (pow(t, 3, P) * g1) % P
    # 2. Exactly one of g(X1), g(X2) is a square (when nonzero)
    l1 = pow(g1, (P - 1) // 2, P)
    l2 = pow(g2, (P - 1) // 2, P)
    assert (l1 == 1) != (l2 == 1)

print("PASS: RFC 9380 secp256k1 SWU map g(X2)=t^3*g(X1) and guaranteed square-root lift verified on 20/20 inputs.")
