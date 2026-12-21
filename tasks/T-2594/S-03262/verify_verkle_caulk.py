#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for VerkleAndCaulkLookups.lean (Library #49)."""
import json
import time


def poly_eval(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % p
    return res


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_divmod(a, b, p):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    if len(a) < len(b):
        return [0], a
    inv_lead = pow(b[-1], -1, p)
    q = [0] * (len(a) - len(b) + 1)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        d = len(a) - len(b)
        c = (a[-1] * inv_lead) % p
        q[d] = c
        for i, bi in enumerate(b):
            a[d + i] = (a[d + i] - c * bi) % p
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return q, a


def check_verkle_multi_opening():
    # Over F_17 (17 - 1 = 16 = 2^4, primitive 16th root omega = 3)
    p = 17
    omega = 3
    m = 8
    w = pow(omega, 2, p)  # primitive 8th root of unity
    dom = [pow(w, i, p) for i in range(m)]
    assert len(set(dom)) == m

    # Build Lagrange interpolation polynomial for 3 Verkle internal nodes
    def interp(vals):
        poly = [0]
        for i in range(m):
            num = [1]
            den = 1
            for j in range(m):
                if i == j:
                    continue
                num = poly_mul(num, [(-dom[j]) % p, 1], p)
                den = (den * (dom[i] - dom[j])) % p
            scale = (vals[i] * pow(den, -1, p)) % p
            term = [(c * scale) % p for c in num]
            poly = [(poly[idx] if idx < len(poly) else 0) + (term[idx] if idx < len(term) else 0) for idx in range(max(len(poly), len(term)))]
            poly = [c % p for c in poly]
        return poly

    nodes = [
        [1, 3, 5, 7, 9, 11, 13, 15],
        [2, 4, 6, 8, 10, 12, 14, 16],
        [5, 2, 8, 1, 9, 4, 12, 3],
    ]
    polys = [interp(v) for v in nodes]
    for f, v in zip(polys, nodes):
        for i in range(m):
            assert poly_eval(f, dom[i], p) == v[i]

    # Open 3 nodes at slots (1, 4, 6) and check Feist-Khovratovich RLC multi-opening!
    slots = [1, 4, 6]
    zs = [dom[s] for s in slots]
    ys = [nodes[j][slots[j]] for j in range(3)]
    qs = []
    for f, z, y in zip(polys, zs, ys):
        q, rem = poly_divmod(poly_sub(f, [y], p), [(-z) % p, 1], p)
        assert rem == [0]
        qs.append(q)

    # Check RLC evaluation identity for all r in F_17 and t not in zs
    for r in range(p):
        g = [0] * max(len(q) for q in qs)
        for j, q in enumerate(qs):
            rj = pow(r, j, p)
            for idx, c in enumerate(q):
                g[idx] = (g[idx] + rj * c) % p
        for t in range(p):
            if t in zs:
                continue
            lhs = poly_eval(g, t, p)
            rhs = sum(pow(r, j, p) * (poly_eval(polys[j], t, p) - ys[j]) * pow(t - zs[j], -1, p) for j in range(3)) % p
            assert lhs == rhs

    # Exhaustive RLC soundness check for nonzero error vector E = [3, 5, 11] over F_17 (k = 3 -> <= 2 roots)
    E = [3, 5, 11]
    bad_r = sum(1 for r in range(p) if sum(pow(r, j, p) * E[j] for j in range(3)) % p == 0)
    assert bad_r <= len(E) - 1
    return {"p": p, "m": m, "rlc_bad_roots": bad_r, "bound": len(E) - 1, "passed": True}


def check_caulk_lookup():
    # Table H of size N = 16 = 2^4 over F_17 (primitive 16th root omega = 3)
    p = 17
    N = 16
    n_bits = 4
    omega = 3
    H = [pow(omega, i, p) for i in range(N)]
    assert len(set(H)) == N
    # Table vanishing Z_H(X) = X^16 - 1
    Z_H = [(-1) % p] + [0] * (N - 1) + [1]

    # Subtable I of size 4 inside H
    I_pts = [H[1], H[5], H[9], H[13]]
    Z_I = [1]
    for a in I_pts:
        Z_I = poly_mul(Z_I, [(-a) % p, 1], p)
        # Verify 4-step recursive-squaring unity chain u_{i+1} = u_i^2, u_4 = 1
        u = a
        for _ in range(n_bits):
            u = (u * u) % p
        assert u == 1

    # 1. Caulk subtable divisibility Z_I | Z_H
    _, rem_H = poly_divmod(Z_H, Z_I, p)
    assert rem_H == [0]

    # 2. Full table polynomial T(X) = 2*X^5 + 7*X^2 + 3, subtable C(X) agreeing on I + blinding
    T_poly = [3, 0, 7, 0, 0, 2]
    # Build C_poly = T_poly mod Z_I (so C agrees on I)
    _, C_poly = poly_divmod(T_poly, Z_I, p)
    for a in I_pts:
        assert poly_eval(C_poly, a, p) == poly_eval(T_poly, a, p)
    _, rem_TC = poly_divmod(poly_sub(T_poly, C_poly, p), Z_I, p)
    assert rem_TC == [0]

    # 3. Caulk zero-knowledge blinding Z_I' = r1 * Z_I, C' = C + r2 * Z_I
    r1, r2 = 5, 11
    Z_I_blind = [(r1 * c) % p for c in Z_I]
    r2_ZI = [(r2 * c) % p for c in Z_I]
    C_blind = [((C_poly[i] if i < len(C_poly) else 0) + (r2_ZI[i] if i < len(r2_ZI) else 0)) % p
               for i in range(max(len(C_poly), len(r2_ZI)))]
    assert poly_divmod(Z_H, Z_I_blind, p)[1] == [0]
    assert poly_divmod(poly_sub(T_poly, C_blind, p), Z_I_blind, p)[1] == [0]
    for a in I_pts:
        assert poly_eval(C_blind, a, p) == poly_eval(C_poly, a, p)
    return {"p": p, "table_N": N, "subtable_m": len(I_pts), "unity_rounds": n_bits, "passed": True}


def main():
    t0 = time.perf_counter()
    r_v = check_verkle_multi_opening()
    r_c = check_caulk_lookup()
    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "verkle_multi_opening": r_v,
        "caulk_lookup": r_c,
        "elapsed_s": elapsed,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
    }))


if __name__ == "__main__":
    main()
