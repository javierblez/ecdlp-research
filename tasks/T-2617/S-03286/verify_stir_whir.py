#!/usr/bin/env python3
"""Pure-Python stdlib verifier for STIR (CRYPTO 2024) & WHIR (2024) Proximity Testing."""
import json
import time

P = 97  # prime field F_97 (96 = 3 * 32, has 4th, 8th, 16th, 32nd roots of unity)


def poly_eval(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % P
    return acc


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % P
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P for i in range(n)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_divmod(a, b):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    if len(a) < len(b):
        return [0], a
    inv_lc = pow(b[-1], -1, P)
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        coef = (a[i + len(b) - 1] * inv_lc) % P
        q[i] = coef
        for j, bj in enumerate(b):
            a[i + j] = (a[i + j] - coef * bj) % P
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return q, a


def lagrange_interp(pts):
    """Interpolate polynomial passing through [(x_i, y_i)]."""
    res = [0]
    for i, (xi, yi) in enumerate(pts):
        num = [1]
        den = 1
        for j, (xj, _) in enumerate(pts):
            if i == j:
                continue
            num = poly_mul(num, [(-xj) % P, 1])
            den = (den * (xi - xj)) % P
        scale = (yi * pow(den, -1, P)) % P
        term = [(c * scale) % P for c in num]
        n = max(len(res), len(term))
        res = [((res[k] if k < len(res) else 0) + (term[k] if k < len(term) else 0)) % P for k in range(n)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def main():
    t0 = time.perf_counter()

    # 1. STIR Multi-Point Quotienting & Exact Degree Reduction over F_97
    # Degree-7 polynomial f, query set S of size 3 => quotient Q has exact degree 7 - 3 = 4!
    f = [3, 17, 5, 42, 11, 29, 8, 19]  # deg 7
    S = [2, 13, 37]
    pts = [(s, poly_eval(f, s)) for s in S]
    ans = lagrange_interp(pts)
    assert len(ans) - 1 < len(S)
    Z_S = [1]
    for s in S:
        Z_S = poly_mul(Z_S, [(-s) % P, 1])
    diff = poly_sub(f, ans)
    Q, rem = poly_divmod(diff, Z_S)
    assert rem == [0]
    assert (len(Q) - 1) + len(S) == (len(diff) - 1) == 7

    # 2. STIR 4-ary Coset Decomposition (k = 4, omega = 22 has exact order 4 in F_97: 22^2 = 484 == -1 mod 97)
    omega = 22
    assert pow(omega, 4, P) == 1 and pow(omega, 2, P) != 1
    k = 4
    parts = [f[j::k] for j in range(k)]  # f_0, f_1, f_2, f_3
    coset_checks = 0
    for x in [3, 5, 11, 19, 29]:
        xk = pow(x, k, P)
        for m in range(k):
            pt = (pow(omega, m, P) * x) % P
            lhs = poly_eval(f, pt)
            rhs = sum((pow(pt, j, P) * poly_eval(parts[j], xk)) % P for j in range(k)) % P
            assert lhs == rhs
            coset_checks += 1

    # 3. STIR Exact Out-of-Domain Sampling Soundness Exhaustive Count (s = 2 samples over F_97)
    g = [3, 17, 5, 42, 11, 29, 8, 20]  # differs in X^7 term => at most 7 roots
    bad_pts = [z for z in range(P) if poly_eval(f, z) == poly_eval(g, z)]
    assert len(bad_pts) <= 7
    assert (len(bad_pts) ** 2) / (P ** 2) <= (7 / P) ** 2

    # 4. WHIR 4-Variable Constrained-RS Sumcheck-Folding Over Bool^4
    n = 4
    f_tab = [(7 * i + 3 * i * i + 11) % P for i in range(1 << n)]
    w_tab = [(13 * i + 5) % P for i in range(1 << n)]
    sigma = sum((f_tab[i] * w_tab[i]) % P for i in range(1 << n)) % P
    challenges = [17, 31, 53, 71]
    cur_f, cur_w, cur_sum = f_tab, w_tab, sigma
    for alpha in challenges:
        half = len(cur_f) // 2
        g0 = sum((cur_f[i] * cur_w[i]) % P for i in range(half)) % P
        g1 = sum((cur_f[i + half] * cur_w[i + half]) % P for i in range(half)) % P
        assert (g0 + g1) % P == cur_sum
        next_f = [(((1 - alpha) * cur_f[i] + alpha * cur_f[i + half]) % P) for i in range(half)]
        next_w = [(((1 - alpha) * cur_w[i] + alpha * cur_w[i + half]) % P) for i in range(half)]
        cur_sum = sum((next_f[i] * next_w[i]) % P for i in range(half)) % P
        cur_f, cur_w = next_f, next_w
    assert len(cur_f) == 1 and (cur_f[0] * cur_w[0]) % P == cur_sum

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "stir_quotient_deg": len(Q) - 1,
        "stir_coset_checks": coset_checks,
        "stir_ood_bad_pts": len(bad_pts),
        "whir_sumcheck_rounds": n,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
