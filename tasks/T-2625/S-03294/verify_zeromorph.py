#!/usr/bin/env python3
"""Pure-Python stdlib verifier for ZeroMorph (EUROCRYPT 2024) Multilinear-to-Univariate PCS."""
import json
import time

P = 101  # prime field F_101


def p_eval(a, x):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % P
    return acc


def p_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % P
    return res


def p_add(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)]


def p_sub(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P for i in range(n)]


def zm_phi(k):
    res = [1]
    for j in range(k):
        factor = [0] * ((1 << j) + 1)
        factor[0] = 1
        factor[1 << j] = 1
        res = p_mul(res, factor)
    return res


def mle_eval(f_vals, u):
    cur = list(f_vals)
    for ui in reversed(u):
        half = len(cur) // 2
        cur = [(((1 - ui) * cur[i] + ui * cur[i + half]) % P) for i in range(half)]
    return cur[0]


def zm_quot_sum(f_vals, u):
    if len(u) == 0:
        return [0]
    half = len(f_vals) // 2
    f0, f1 = f_vals[:half], f_vals[half:]
    un = u[-1]
    f_fold = [(((1 - un) * f0[i] + un * f1[i]) % P) for i in range(half)]
    qn = p_sub(f1, f0)
    sub = zm_quot_sum(f_fold, u[:-1])
    one_plus_x = [0] * (half + 1)
    one_plus_x[0] = 1
    one_plus_x[half] = 1
    x_pow = [0] * (half + 1)
    x_pow[half] = 1
    coef_qn = p_sub(x_pow, [(un * c) % P for c in one_plus_x])
    return p_add(p_mul(one_plus_x, sub), p_mul(coef_qn, qn))


def main():
    t0 = time.perf_counter()

    # 1. Verify O(k) closed-form (X - 1) * Phi_k(X) == X^(2^k) - 1 for k = 0..5
    for k in range(6):
        phi_k = zm_phi(k)
        assert phi_k == [1] * (1 << k)
        for x in [2, 3, 7, 19, 53]:
            lhs = ((x - 1) * p_eval(phi_k, x)) % P
            rhs = (pow(x, 1 << k, P) - 1) % P
            assert lhs == rhs

    # 2. Verify Exact ZeroMorph Master Identity for n = 4 (16-coeff multilinear witness) across 10 eval points!
    n = 4
    f_vals = [(3 * i * i + 7 * i + 11) % P for i in range(1 << n)]
    phi_n = zm_phi(n)
    eval_checks = 0
    for seed in range(10):
        u = [(13 * seed + 5 * k + 2) % P for k in range(n)]
        v = mle_eval(f_vals, u)
        lhs = p_sub(f_vals, [(v * c) % P for c in phi_n])
        rhs = zm_quot_sum(f_vals, u)
        # Trim trailing zeros and compare exact polynomial identity!
        while len(lhs) > 1 and lhs[-1] == 0:
            lhs.pop()
        while len(rhs) > 1 and rhs[-1] == 0:
            rhs.pop()
        assert lhs == rhs
        eval_checks += 1

    # 3. Tampered claimed evaluation v_bad != v -> residual polynomial nonzero, vanishes on <= 2^n - 1 points!
    u0 = [7, 13, 19, 29]
    v0 = mle_eval(f_vals, u0)
    v_bad = (v0 + 1) % P
    res_bad = p_sub(p_sub(f_vals, [(v_bad * c) % P for c in phi_n]), zm_quot_sum(f_vals, u0))
    false_accepts = sum(1 for x in range(P) if p_eval(res_bad, x) == 0)
    assert false_accepts <= (1 << n) - 1

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "zeromorph_n": n,
        "master_identity_points_verified": eval_checks,
        "tampered_eval_false_accepts": false_accepts,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
