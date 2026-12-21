#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for LogUpAndCQLookups (Library #53)."""
import json
import time

P = 17  # prime field with multiplicative subgroup H of order 8 (g = 2, 2^8 = 1 mod 17) and K of order 4 (g^2 = 4)


def poly_add(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)]


def poly_sub(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P for i in range(n)]


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % P
    return res


def poly_scale(c, a):
    return [(c * x) % P for x in a]


def poly_eval(a, x):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % P
    return acc


def poly_divmod(num, den):
    a = list(num)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    b = list(den)
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    deg_b = len(b) - 1
    inv_lb = pow(b[-1], -1, P)
    q = [0] * max(1, len(a) - deg_b)
    while len(a) - 1 >= deg_b and any(a):
        d = len(a) - 1 - deg_b
        coef = (a[-1] * inv_lb) % P
        q[d] = coef
        for i in range(len(b)):
            a[d + i] = (a[d + i] - coef * b[i]) % P
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return q, a


def lagrange_basis(domain, idx):
    xi = domain[idx]
    num = [1]
    den = 1
    for j, xj in enumerate(domain):
        if j != idx:
            num = poly_mul(num, [(-xj) % P, 1])
            den = (den * (xi - xj)) % P
    return poly_scale(pow(den, -1, P), num)


def main():
    t0 = time.perf_counter()

    # Multiplicative subgroups H (|H| = 8, gen 2) and K (|K| = 4, gen 4) in F_17*
    H = [pow(2, i, P) for i in range(8)]
    K = [pow(4, j, P) for j in range(4)]
    assert len(set(H)) == 8 and len(set(K)) == 4
    # Table values t on H, valid witness f on K (all values in t), and cheating witness f_bad (value 13 not in t)
    t_vals = [1, 3, 5, 7, 9, 11, 14, 15]
    f_idx = [1, 4, 1, 6]  # values [3, 9, 3, 14]
    f_vals = [t_vals[i] for i in f_idx]
    m_vals = [f_idx.count(i) for i in range(8)]

    # 1. LogUp completeness across all non-pole challenges beta in F_17
    poles = {(-v) % P for v in t_vals}
    comp_ok = 0
    for beta in range(P):
        if beta in poles:
            continue
        lhs = sum(pow((beta + v) % P, -1, P) for v in f_vals) % P
        rhs = sum((m_vals[i] * pow((beta + t_vals[i]) % P, -1, P)) % P for i in range(8)) % P
        assert lhs == rhs
        comp_ok += 1

    # 2. LogUp soundness against cheating witness f_bad = [3, 9, 13, 14] (13 not in t)
    f_bad = [3, 9, 13, 14]
    S_bad = set(t_vals) | set(f_bad)
    poles_bad = {(-v) % P for v in S_bad}
    false_accepts = 0
    for beta in range(P):
        if beta in poles_bad:
            continue
        lhs = sum(pow((beta + v) % P, -1, P) for v in f_bad) % P
        rhs = sum((m_vals[i] * pow((beta + t_vals[i]) % P, -1, P)) % P for i in range(8)) % P
        if lhs == rhs:
            false_accepts += 1
    assert false_accepts <= len(S_bad) - 1

    # 3. CQ Cached Quotients sparse linearity + Aurora constant-term sum check!
    Z_H = [(-1) % P] + [0] * 7 + [1]  # X^8 - 1
    Z_K = [(-1) % P] + [0] * 3 + [1]  # X^4 - 1
    L_H = [lagrange_basis(H, i) for i in range(8)]
    L_K = [lagrange_basis(K, j) for j in range(4)]

    # Table polynomial T interpolating t_vals on H
    T_poly = [0]
    for i in range(8):
        T_poly = poly_add(T_poly, poly_scale(t_vals[i], L_H[i]))

    # Precomputed cached quotients q_i = (L_i * T - t_i * L_i) / Z_H
    q_cached = []
    for i in range(8):
        num = poly_sub(poly_mul(L_H[i], T_poly), poly_scale(t_vals[i], L_H[i]))
        qi, rem = poly_divmod(num, Z_H)
        assert all(c == 0 for c in rem)
        q_cached.append(qi)

    # Pick non-pole challenge beta = 4
    beta = 4
    assert beta not in poles
    active_I = [i for i in range(8) if m_vals[i] != 0]  # only 3 active entries out of 8!
    a_vals = {i: (m_vals[i] * pow((t_vals[i] + beta) % P, -1, P)) % P for i in active_I}

    # Build sparse A, M, and Q_A using ONLY active_I
    A_poly, M_poly, QA_sparse = [0], [0], [0]
    for i in active_I:
        A_poly = poly_add(A_poly, poly_scale(a_vals[i], L_H[i]))
        M_poly = poly_add(M_poly, poly_scale(m_vals[i], L_H[i]))
        QA_sparse = poly_add(QA_sparse, poly_scale(a_vals[i], q_cached[i]))

    # Exact global table-side identity A * (T + beta) - M == QA_sparse * Z_H
    lhs_cq = poly_sub(poly_mul(A_poly, poly_add(T_poly, [beta])), M_poly)
    rhs_cq = poly_mul(QA_sparse, Z_H)
    diff_cq = poly_sub(lhs_cq, rhs_cq)
    assert all(c == 0 for c in diff_cq)

    # Witness-side polynomial B and Aurora constant-term sum check |H| * A(0) == |K| * B(0)
    F_poly, B_poly = [0], [0]
    for j in range(4):
        F_poly = poly_add(F_poly, poly_scale(f_vals[j], L_K[j]))
        B_poly = poly_add(B_poly, poly_scale(pow((f_vals[j] + beta) % P, -1, P), L_K[j]))
    _, rem_K = poly_divmod(poly_sub(poly_mul(B_poly, poly_add(F_poly, [beta])), [1]), Z_K)
    assert all(c == 0 for c in rem_K)

    sum_A_H = sum(poly_eval(A_poly, w) for w in H) % P
    sum_B_K = sum(poly_eval(B_poly, w) for w in K) % P
    assert sum_A_H == (8 * A_poly[0]) % P
    assert sum_B_K == (4 * B_poly[0]) % P
    assert (8 * A_poly[0]) % P == (4 * B_poly[0]) % P

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field_p": P,
        "table_size_N": 8,
        "witness_size_M": 4,
        "active_entries": len(active_I),
        "logup_completeness_challenges": comp_ok,
        "logup_false_accepts": false_accepts,
        "logup_soundness_max": len(S_bad) - 1,
        "cq_cached_quotient_exact": True,
        "aurora_constant_term_check_ok": True,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
