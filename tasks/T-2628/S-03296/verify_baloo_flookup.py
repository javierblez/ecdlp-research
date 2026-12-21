#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Flookup (2022) & Baloo (ASIACRYPT 2022) Sublinear Lookups."""
import json
import time

P = 101  # prime field F_101


def p_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % P
    return res


def p_eval(a, x):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % P
    return acc


def p_deriv(a):
    return [(i * a[i]) % P for i in range(1, len(a))] or [0]


def vanish_poly(S):
    res = [1]
    for t in S:
        res = p_mul(res, [(-t) % P, 1])
    return res


def main():
    t0 = time.perf_counter()

    # 1. Flookup Subtable Vanishing Factorization & Logarithmic Derivative over F_101
    T = list(range(1, 21))  # size N = 20 full table
    S = [2, 5, 11, 17]  # size k = 4 active subtable
    T_minus_S = [t for t in T if t not in S]
    Z_T = vanish_poly(T)
    Z_S = vanish_poly(S)
    Z_comp = vanish_poly(T_minus_S)
    assert p_mul(Z_S, Z_comp) == Z_T

    dZ_S = p_deriv(Z_S)
    flookup_checks = 0
    for x in range(P):
        if x in S:
            continue
        lhs = (p_eval(dZ_S, x) * pow(p_eval(Z_S, x), -1, P)) % P
        rhs = sum(pow((x - t) % P, -1, P) for t in S) % P
        assert lhs == rhs
        flookup_checks += 1

    # 2. Baloo Sparse-Matrix Bivariate Lookup Check (m = 8 witness lookups into k = 4 subtable)
    t_I = S  # [2, 5, 11, 17]
    idx = [0, 2, 1, 3, 2, 0, 3, 1]
    m, k = len(idx), len(t_I)
    f = [t_I[j] for j in idx]

    # Honest witness passes for ALL 101 challenges r in F_101!
    for r in range(P):
        lhs = sum((f[i] * pow(r, i, P)) % P for i in range(m)) % P
        rhs = sum(
            (t_I[j] * sum((pow(r, i, P) if idx[i] == j else 0) for i in range(m))) % P
            for j in range(k)
        ) % P
        assert lhs == rhs

    # Tampered witness entry -> passes on at most m = 8 challenges out of 101!
    f_bad = list(f)
    f_bad[5] = (f_bad[5] + 1) % P
    false_accepts = 0
    for r in range(P):
        lhs = sum((f_bad[i] * pow(r, i, P)) % P for i in range(m)) % P
        rhs = sum(
            (t_I[j] * sum((pow(r, i, P) if idx[i] == j else 0) for i in range(m))) % P
            for j in range(k)
        ) % P
        if lhs == rhs:
            false_accepts += 1
    assert false_accepts <= m

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "flookup_log_deriv_points_verified": flookup_checks,
        "baloo_honest_challenges_verified": P,
        "baloo_tampered_false_accepts": false_accepts,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
