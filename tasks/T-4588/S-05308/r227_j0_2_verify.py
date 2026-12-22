#!/usr/bin/env python3
"""Self-contained verifier for Velu 2-isogeny codomain curve map and dual [2] scaling over secp256k1 prime F_p."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
rng = random.Random(227101)

for i in range(20):
    a = rng.randrange(1, P)
    x = rng.randrange(1, P)
    y = rng.randrange(1, P)
    # Solve for b so (x, y) lies on y^2 = x^3 + a*x^2 + b*x
    b = ((y * y - pow(x, 3, P) - a * x * x) * pow(x, -1, P)) % P
    assert (y * y - (pow(x, 3, P) + a * x * x + b * x)) % P == 0
    # 2-isogeny phi(x, y) = (X, Y) onto Y^2 = X^3 + a'*X^2 + b'*X
    ap = (-2 * a) % P
    bp = (a * a - 4 * b) % P
    xi = pow(x, -1, P)
    X = (x + a + b * xi) % P
    Y = (y * (1 - b * xi * xi)) % P
    assert (Y * Y - (pow(X, 3, P) + ap * X * X + bp * X)) % P == 0
    # Dual codomain parameters: a'' = 4*a, b'' = 16*b
    app = (-2 * ap) % P
    bpp = (ap * ap - 4 * bp) % P
    assert app == (4 * a) % P and bpp == (16 * b) % P

print("PASS: Velu 2-isogeny codomain curve map and dual [2]-scaling (a''=4a, b''=16b) verified on 20/20 curves over secp256k1 F_p.")
