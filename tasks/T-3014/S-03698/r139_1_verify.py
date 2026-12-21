#!/usr/bin/env python3
import random

def factor_over_fb(n, fb):
    exps = [0] * len(fb)
    for i, pr in enumerate(fb):
        while n % pr == 0:
            exps[i] += 1; n //= pr
    return exps if n == 1 else None

def gauss_mod(mat, rhs, q):
    m = len(mat); n = len(mat[0])
    A = [row[:] + [rhs[i] % q] for i, row in enumerate(mat)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] % q != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], q - 2, q)
        A[r] = [(x * inv) % q for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % q for j in range(n + 1)]
        piv_cols.append(c); r += 1
        if r == n: break
    assert len(piv_cols) == n
    return [A[i][n] for i in range(n)]

def main():
    p = 2039  # safe prime: p - 1 = 2 * 1019
    q = 1019
    g = pow(7, 2, p)  # generator of order q = 1019 subgroup
    assert pow(g, q, p) == 1 and g != 1
    fb = [2, 3, 5, 7, 11, 13, 17, 19]
    rng = random.Random(20261391)
    mat, rhs = [], []
    col_hits = [0] * len(fb)
    k = 1
    while len(mat) < len(fb) + 15 or min(col_hits) < 2:
        val = pow(g, k, p)
        exps = factor_over_fb(val, fb)
        if exps is not None:
            mat.append(exps); rhs.append(k % q)
            for i, e in enumerate(exps):
                if e > 0: col_hits[i] += 1
        k += 1
    fb_logs = gauss_mod(mat, rhs, q)
    solved = 0
    for _ in range(20):
        x = rng.randrange(1, q)
        h = pow(g, x, p)
        for s in range(1, q):
            val = (h * pow(g, s, p)) % p
            exps = factor_over_fb(val, fb)
            if exps is not None:
                x_rec = (sum(e * l for e, l in zip(exps, fb_logs)) - s) % q
                assert x_rec == x
                solved += 1
                break
    assert solved == 20
    print(f"PASS: R139.1 executed REAL FFDLP index calculus (B={len(fb)} primes, Gaussian elim mod q={q}) solving {solved}/20 instances in F_{p}^*")

if __name__ == "__main__":
    main()
