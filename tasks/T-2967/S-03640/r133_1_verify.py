#!/usr/bin/env python3
import random

# Pure-Python exact LLL lattice reduction (Rational / float Gram-Schmidt with integer basis)
def dot(u, v):
    return sum(a * b for a, b in zip(u, v))

def gs(B):
    n = len(B)
    Bstar = []
    mu = [[0.0] * n for _ in range(n)]
    norm2 = [0.0] * n
    for i in range(n):
        v = [float(x) for x in B[i]]
        for j in range(i):
            if norm2[j] > 0:
                mu[i][j] = dot(B[i], Bstar[j]) / norm2[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(len(v))]
        Bstar.append(v)
        norm2[i] = dot(v, v)
    return Bstar, mu, norm2

def lll(basis, delta=0.99):
    B = [list(row) for row in basis]
    n = len(B)
    Bstar, mu, norm2 = gs(B)
    k = 1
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
    # Real HNP key-recovery test on a 24-bit prime order q with 6-bit biased nonces (m=6 samples)
    q = 16777259  # 24-bit prime
    B_bound = 1 << 14  # 10 MSBs leaked (nonces < 2^14 << 2^24)
    rng = random.Random(20261331)
    recovered = 0
    for trial in range(25):
        alpha = rng.randrange(1, q)
        m = 6
        ts, us, ks, cs = [], [], [], []
        for _ in range(m):
            t = rng.randrange(1, q)
            k = rng.randrange(1, B_bound)
            u = (k - t * alpha) % q
            c = (t * alpha + u - k) // q
            assert k == t * alpha + u - c * q
            ts.append(t); us.append(u); ks.append(k); cs.append(c)
        # Build (m+2)x(m+2) scaled Kannan lattice
        dim = m + 2
        basis = []
        for i in range(m):
            row = [0] * dim; row[i] = q * q
            basis.append(row)
        basis.append([q * t for t in ts] + [B_bound, 0])
        basis.append([q * u for u in us] + [0, q * B_bound])
        # Verify exact target membership
        target = [q * k for k in ks] + [alpha * B_bound, q * B_bound]
        lin_comb = [0] * dim
        for i in range(m):
            for d in range(dim): lin_comb[d] += (-cs[i]) * basis[i][d]
        for d in range(dim): lin_comb[d] += alpha * basis[m][d] + basis[m + 1][d]
        assert lin_comb == target
        # Run pure-Python LLL and recover alpha directly!
        red = lll(basis)
        found = False
        for v in red:
            if abs(v[-1]) == q * B_bound:
                sgn = 1 if v[-1] == q * B_bound else -1
                cand = (sgn * v[-2] // B_bound) % q
                if cand == alpha:
                    found = True; break
        if found: recovered += 1
    assert recovered == 25, f"Expected 25/25 LLL recoveries, got {recovered}"
    print(f"PASS: R133.1 verified exact Kannan lattice membership & 25/25 pure-Python LLL secret-key recoveries on 24-bit prime order q={q}")

if __name__ == "__main__":
    main()
