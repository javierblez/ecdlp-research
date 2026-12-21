#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for MarlinHolographicSNARK (Library #68)."""
import json
import random
import time

P = 97  # F_97 has multiplicative subgroup H of order N = 8 (generator g = 22: 22^8 = 1 mod 97)


def poly_eval(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % P
    return acc


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122168)
    # Find generator of order 8 in F_97* (96 / 8 = 12, primitive root 5 => 5^12 mod 97)
    g = pow(5, 12, P)
    N = 8
    H = [pow(g, i, P) for i in range(N)]
    assert len(set(H)) == N and pow(g, N, P) == 1
    for k in range(1, N):
        assert sum(pow(a, k, P) for a in H) % P == 0

    # 1. Marlin univariate sum-check completeness & iff on degree < 8 polynomial + vanishing multiple
    f_low = [rng.randrange(P) for _ in range(N)]
    sigma = sum(poly_eval(f_low, a) for a in H) % P
    assert sigma == (N * f_low[0]) % P
    # Add arbitrary multiple h * (X^8 - 1)
    h_rand = [rng.randrange(P) for _ in range(4)]
    sigma_full = 0
    for a in H:
        val = (poly_eval(f_low, a) + poly_eval(h_rand, a) * (pow(a, N, P) - 1)) % P
        sigma_full = (sigma_full + val) % P
    assert sigma_full == sigma

    # 2. Marlin O(1) normalized subgroup Lagrange kernel L_a(X) = (a / N) * (X^N - 1) / (X - a)
    invN = pow(N, -1, P)
    def marlin_L(a, x):
        if x == a:
            return 1
        return (a * invN * (pow(x, N, P) - 1) * pow((x - a) % P, -1, P)) % P

    # Verify exact Kronecker delta on H and exact match with polynomial Q_a(x) on arbitrary alpha not in H
    for a in H:
        for b in H:
            assert marlin_L(a, b) == (1 if b == a else 0)
    alpha = next(x for x in range(1, P) if x not in H)
    beta = next(x for x in range(alpha + 1, P) if x not in H)
    for a in H:
        q_val = sum(pow(a, N - 1 - k, P) * pow(alpha, k, P) for k in range(N)) % P
        assert (a * invN * q_val) % P == marlin_L(a, alpha)

    # 3. Holographic sparse matrix indexing (K = 6 nonzeros in 8x8) & Lincheck reduction
    entries = [(H[0], H[2], 7), (H[1], H[5], 13), (H[3], H[3], 29), (H[4], H[7], 41), (H[6], H[1], 53), (H[7], H[0], 61)]
    M = {(x, y): 0 for x in H for y in H}
    for r, c, v in entries:
        M[(r, c)] = (M[(r, c)] + v) % P
    dense_eval = sum(M[(x, y)] * marlin_L(x, alpha) * marlin_L(y, beta) for x in H for y in H) % P
    sparse_eval = sum(v * marlin_L(r, alpha) * marlin_L(c, beta) for r, c, v in entries) % P
    assert dense_eval == sparse_eval

    z = {y: rng.randrange(P) for y in H}
    lin_lhs = sum((sum(M[(x, y)] * z[y] for y in H) % P) * marlin_L(x, alpha) for x in H) % P
    lin_rhs = sum((sum(M[(x, y)] * marlin_L(x, alpha) for x in H) % P) * z[y] for y in H) % P
    assert lin_lhs == lin_rhs

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field_p": P,
        "subgroup_N": N,
        "univariate_sumcheck_ok": sigma_full == sigma,
        "o1_lagrange_ok": True,
        "holographic_sparse_eq_dense": dense_eval == sparse_eval,
        "lincheck_ok": lin_lhs == lin_rhs,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
