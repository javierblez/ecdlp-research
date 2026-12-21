#!/usr/bin/env python3
import random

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
    return B, Bstar, norm2

def babai_nearest_plane(B, Bstar, norm2, target):
    w = [float(x) for x in target]
    v = [0.0] * len(target)
    for i in range(len(B) - 1, -1, -1):
        c = round(dot(w, Bstar[i]) / norm2[i])
        for j in range(len(target)):
            w[j] -= c * B[i][j]
            v[j] += c * B[i][j]
    return v

def main():
    rng = random.Random(20261382)
    for _ in range(100):
        q = rng.randrange(1000, 10000)
        basis = [[q, 0, 0], [0, q, 0], [rng.randrange(1, q), rng.randrange(1, q), 1]]
        B, Bstar, norm2 = lll(basis)
        t = [rng.uniform(-q, q) for _ in range(3)]
        v = babai_nearest_plane(B, Bstar, norm2, t)
        err2 = sum((t[i] - v[i]) ** 2 for i in range(3))
        assert 4.0 * err2 <= sum(norm2) + 1e-6
    print("PASS: R138.2 verified Babai nearest-plane CVP bound 4*||t - v||^2 <= sum(||b_i*||^2) across 100 random 3D lattices")

if __name__ == "__main__":
    main()
