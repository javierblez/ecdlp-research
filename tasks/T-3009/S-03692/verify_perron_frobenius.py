#!/usr/bin/env python3
"""Independent numerical verification of the Perron-Frobenius Theorem (1907/1912),
Collatz-Wielandt min-max bounds, row-sum bounds, left/right positive eigenpairs,
and strict spectral gap across 35 strictly positive matrices."""

import json
import math
import random


def matvec(A, x):
    return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]


def transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def power_iter(A, steps=400):
    n = len(A)
    v = [1.0 / n] * n
    for _ in range(steps):
        Av = matvec(A, v)
        s = sum(Av)
        v = [x / s for x in Av]
    Av = matvec(A, v)
    rho = sum(Av) / sum(v)
    res = max(abs(Av[i] - rho * v[i]) for i in range(n))
    return rho, v, res


def main():
    rng = random.Random(20260419)
    max_res = 0.0
    max_lr_diff = 0.0
    min_gap = 1e9
    matrices_checked = 0

    # 1. Exact 2x2 analytical positive matrices (exact eigenvalues known via quadratic formula)
    exact_2x2 = [
        [[2.0, 1.0], [1.0, 2.0]],
        [[3.0, 2.0], [4.0, 1.0]],
        [[1.0, 5.0], [2.0, 3.0]],
        [[0.7, 0.3], [0.2, 0.8]],
        [[10.0, 0.1], [0.2, 4.0]],
    ]
    for A in exact_2x2:
        tr = A[0][0] + A[1][1]
        det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        disc = math.sqrt(tr * tr - 4.0 * det)
        lam1 = 0.5 * (tr + disc)
        lam2 = 0.5 * (tr - disc)
        assert abs(lam2) < lam1
        min_gap = min(min_gap, lam1 - abs(lam2))
        rho, v, res = power_iter(A)
        rho_l, w, res_l = power_iter(transpose(A))
        assert abs(rho - lam1) < 1e-11
        assert abs(rho - rho_l) < 1e-11
        assert all(x > 0 for x in v) and all(x > 0 for x in w)
        row_sums = [sum(row) for row in A]
        assert min(row_sums) - 1e-11 <= rho <= max(row_sums) + 1e-11
        max_res = max(max_res, res, res_l)
        max_lr_diff = max(max_lr_diff, abs(rho - rho_l))
        matrices_checked += 1

    # 2. 30 random strictly positive n x n matrices (n = 3..8):
    # verify right/left Perron eigenpairs, row-sum bounds, and Collatz-Wielandt min-max on 10 random probes each
    cw_probes = 0
    for _ in range(30):
        n = rng.randint(3, 8)
        A = [[rng.uniform(0.2, 5.0) for _ in range(n)] for _ in range(n)]
        rho, v, res = power_iter(A, steps=500)
        rho_l, w, res_l = power_iter(transpose(A), steps=500)
        assert res < 1e-10 and res_l < 1e-10
        assert abs(rho - rho_l) < 1e-10
        assert all(x > 0 for x in v) and all(x > 0 for x in w)
        row_sums = [sum(row) for row in A]
        assert min(row_sums) - 1e-10 <= rho <= max(row_sums) + 1e-10
        for _ in range(10):
            x = [rng.uniform(0.05, 3.0) for _ in range(n)]
            Ax = matvec(A, x)
            ratios = [Ax[i] / x[i] for i in range(n)]
            assert min(ratios) - 1e-10 <= rho <= max(ratios) + 1e-10
            cw_probes += 1
        # Verify deflated matrix (A - rho * v w^T / (w^T v)) has strictly smaller spectral radius
        dot_wv = sum(w[i] * v[i] for i in range(n))
        B = [[A[i][j] - rho * v[i] * w[j] / dot_wv for j in range(n)] for i in range(n)]
        # Estimate ||B^20||^(1/20)
        u = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        for _ in range(30):
            u = matvec(B, u)
            nm = math.sqrt(sum(z * z for z in u))
            if nm < 1e-15:
                break
            u = [z / nm for z in u]
        Bu = matvec(B, u)
        sec_norm = math.sqrt(sum(z * z for z in Bu))
        assert sec_norm < rho - 1e-6
        min_gap = min(min_gap, rho - sec_norm)
        max_res = max(max_res, res, res_l)
        max_lr_diff = max(max_lr_diff, abs(rho - rho_l))
        matrices_checked += 1

    out = {
        "theorem": "Perron-Frobenius Theorem (1907/1912)",
        "matrices_verified": matrices_checked,
        "collatz_wielandt_probes": cw_probes,
        "max_eigen_residual": round(max_res, 14),
        "max_left_right_rho_diff": round(max_lr_diff, 14),
        "min_spectral_gap": round(min_gap, 6),
        "all_checks_pass": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
