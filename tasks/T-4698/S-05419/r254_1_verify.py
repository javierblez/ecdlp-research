#!/usr/bin/env python3
"""Self-contained verifier for R254.1: ECDSA HNP linearized congruence + exact-Fraction LLL biased-nonce key recovery."""
import random
from fractions import Fraction

# secp256k1 order n
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def lll_reduce(basis, delta=Fraction(3, 4)):
    """Pure-Python exact-rational LLL reduction."""
    B = [list(map(int, v)) for v in basis]
    m = len(B)
    n = len(B[0])

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def gs():
        Bstar = [[Fraction(0)] * n for _ in range(m)]
        mu = [[Fraction(0)] * m for _ in range(m)]
        norm2 = [Fraction(0)] * m
        for i in range(m):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                if norm2[j] > 0:
                    mu[i][j] = dot(B[i], Bstar[j]) / norm2[j]
                    for t in range(n):
                        v[t] -= mu[i][j] * Bstar[j][t]
            Bstar[i] = v
            norm2[i] = dot(v, v)
        return Bstar, mu, norm2

    Bstar, mu, norm2 = gs()
    k = 1
    while k < m:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                for t in range(n):
                    B[k][t] -= q * B[j][t]
                Bstar, mu, norm2 = gs()
        if norm2[k] >= (delta - mu[k][k - 1] ** 2) * norm2[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, norm2 = gs()
            k = max(k - 1, 1)
    return B

def main():
    rng = random.Random(20260432)
    # 1. Exact algebraic check on 50 random ECDSA signatures over secp256k1 order N
    for _ in range(50):
        d = rng.randrange(1, N)
        k = rng.randrange(1, N)
        h = rng.randrange(1, N)
        r = rng.randrange(1, N)
        s = (pow(k, -1, N) * (h + r * d)) % N
        s_inv = pow(s, -1, N)
        m = (s * k - (h + r * d)) // N
        q = (s_inv * s - 1) // N
        assert s * k == h + r * d + m * N
        assert s_inv * s == 1 + q * N
        lhs = k
        rhs = s_inv * h + (s_inv * r) * d + (s_inv * m - q * k) * N
        assert lhs == rhs

    # 2. Real LLL biased-nonce HNP key recovery on 10 instances (Mersenne prime 2^31-1, 11-bit MSB leak)
    p31 = (1 << 31) - 1
    B_bound = 1 << 20
    num_sigs = 6
    recovered = 0
    for _ in range(10):
        d_true = rng.randrange(1, p31)
        ts, us = [], []
        for _ in range(num_sigs):
            k = rng.randrange(1, B_bound)
            h = rng.randrange(1, p31)
            r = rng.randrange(1, p31)
            s = (pow(k, -1, p31) * (h + r * d_true)) % p31
            s_inv = pow(s, -1, p31)
            ts.append((s_inv * r) % p31)
            us.append((s_inv * h) % p31)
        # Balanced integer Kannan embedding lattice:
        # Target v = row_u + d * row_t - sum c_i * row_i = (p31*k_i, ..., d*B_bound, p31*B_bound)
        dim = num_sigs + 2
        basis = []
        for i in range(num_sigs):
            row = [0] * dim
            row[i] = p31 * p31
            basis.append(row)
        basis.append([p31 * t for t in ts] + [B_bound, 0])
        basis.append([p31 * u for u in us] + [0, p31 * B_bound])
        red = lll_reduce(basis)
        found = False
        for v in red:
            if abs(v[-1]) == p31 * B_bound and v[-2] % B_bound == 0:
                sign = 1 if v[-1] == p31 * B_bound else -1
                d_cand = (sign * (v[-2] // B_bound)) % p31
                if d_cand == d_true:
                    found = True
                    break
        if found:
            recovered += 1

    print(f"ALGEBRAIC_CHECKS=50/50 LLL_HNP_RECOVERED={recovered}/10")
    assert recovered == 10, f"Expected 10/10 HNP recoveries, got {recovered}/10"
    print("PASS: R254.1 HNP linearized congruence and LLL biased-nonce key recovery verified.")

if __name__ == "__main__":
    main()
