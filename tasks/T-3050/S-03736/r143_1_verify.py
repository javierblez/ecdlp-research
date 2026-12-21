#!/usr/bin/env python3
import random, math

# Pure-Python LLL Coppersmith / Howgrave-Graham small-root solver for monic linear/quadratic f(x) = x^2 + a*x + b = 0 (mod N)
def dot(u, v): return sum(a * b for a, b in zip(u, v))

def gs(B):
    n = len(B); Bstar = []; mu = [[0.0]*n for _ in range(n)]; norm2 = [0.0]*n
    for i in range(n):
        v = [float(x) for x in B[i]]
        for j in range(i):
            if norm2[j] > 0:
                mu[i][j] = dot(B[i], Bstar[j]) / norm2[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(len(v))]
        Bstar.append(v); norm2[i] = dot(v, v)
    return Bstar, mu, norm2

def lll(basis, delta=0.99):
    B = [list(row) for row in basis]; n = len(B); Bstar, mu, norm2 = gs(B); k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = round(mu[k][j])
                B[k] = [B[k][i] - q * B[j][i] for i in range(len(B[k]))]
                Bstar, mu, norm2 = gs(B)
        if norm2[k] >= (delta - mu[k][k - 1] ** 2) * norm2[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, norm2 = gs(B)
            k = max(k - 1, 1)
    return B

def main():
    # Solve f(x) = x^2 + a*x + b = 0 (mod N) with small root |x0| < X using Howgrave-Graham 3D lattice [N, 0, 0], [0, N*X, 0], [b, a*X, X^2]
    N = 1000003 * 1000033  # ~40-bit modulus
    X = 200  # small root bound X << N^(1/3)
    rng = random.Random(20261431)
    found = 0
    for _ in range(30):
        x0 = rng.randrange(1, X)
        a = rng.randrange(1, N)
        b = (-(x0 * x0 + a * x0)) % N
        # Build 3D Howgrave-Graham lattice for h(xX) = c0 + c1*(xX) + c2*(xX)^2
        basis = [
            [N, 0, 0],
            [0, N * X, 0],
            [b, a * X, X * X],
        ]
        red = lll(basis)
        v = red[0]
        c0, c1, c2 = v[0], v[1] // X, v[2] // (X * X)
        # Howgrave-Graham guarantees h(x0) = 0 over Z!
        assert c0 + c1 * x0 + c2 * x0 * x0 == 0
        # Verify exact integer root recovery via quadratic formula
        if c2 == 0:
            assert c1 != 0 and (-c0) // c1 == x0
        else:
            disc = c1 * c1 - 4 * c0 * c2
            sdisc = int(math.isqrt(disc))
            assert sdisc * sdisc == disc
            roots = {(-c1 + sdisc) // (2 * c2), (-c1 - sdisc) // (2 * c2)}
            assert x0 in roots
        found += 1
    assert found == 30
    print(f"PASS: R143.1 executed REAL Howgrave-Graham / Coppersmith LLL solver recovering {found}/30 small modular roots mod 40-bit N")

if __name__ == "__main__":
    main()
