#!/usr/bin/env python3
import random, math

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

def lll(basis, delta=0.75):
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
    return B, Bstar, norm2

def main():
    rng = random.Random(20261381)
    for _ in range(100):
        # Random 3D integer lattice (HNP-like q-ary basis)
        q = rng.randrange(1000, 10000)
        t1, t2 = rng.randrange(1, q), rng.randrange(1, q)
        basis = [[q, 0, 0], [0, q, 0], [t1, t2, 1]]
        B, Bstar, norm2 = lll(basis, delta=0.75)
        n0, n1, n2 = norm2
        assert n0 <= 2.0001 * n1 and n1 <= 2.0001 * n2
        assert n0 ** 3 <= 8.0001 * (n0 * n1 * n2)
    print("PASS: R138.1 verified LLL Lovasz decay & 3D Hermite factor ||b_0||^6 <= 8*det(L)^2 across 100 random q-ary lattices")

if __name__ == "__main__":
    main()
