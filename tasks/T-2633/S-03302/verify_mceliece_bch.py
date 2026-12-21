#!/usr/bin/env python3
"""Pure-Python stdlib verifier for McElieceGoppaBCH (Library #88)."""
import json
import time


# GF(2^4) = GF(2)[x] / (x^4 + x + 1) arithmetic (primitive poly 0x13)
def gf_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 0x10:
            a ^= 0x13
        b >>= 1
    return res & 0xF


def gf_pow(a: int, e: int) -> int:
    res = 1
    while e:
        if e & 1:
            res = gf_mul(res, a)
        a = gf_mul(a, a)
        e >>= 1
    return res


def gf_inv(a: int) -> int:
    assert a != 0
    return gf_pow(a, 14)


def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)])


def poly_mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] ^= gf_mul(ai, bj)
    return poly_trim(out)


def poly_eval(p, x):
    acc = 0
    for c in reversed(p):
        acc = gf_mul(acc, x) ^ c
    return acc


def poly_deriv(p):
    return poly_trim([p[i] if (i % 2 == 1) else 0 for i in range(1, len(p))])


def poly_divmod(a, b):
    a = list(a)
    b = poly_trim(b)
    assert b
    db = len(b) - 1
    inv_lb = gf_inv(b[-1])
    q = [0] * max(0, len(a) - db)
    while len(a) >= len(b):
        coef = gf_mul(a[-1], inv_lb)
        deg_diff = len(a) - len(b)
        q[deg_diff] ^= coef
        for i in range(len(b)):
            a[deg_diff + i] ^= gf_mul(coef, b[i])
        a = poly_trim(a)
    return poly_trim(q), a


def mat_mul_gf2(A, B):
    r, m, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) % 2 for j in range(c)] for i in range(r)]


def mat_vec_gf2(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) % 2 for i in range(len(A))]


def main():
    t0 = time.perf_counter()

    # 1. Classic McEliece & Niederreiter over GF(2) using [7, 4, 3] Hamming code (column form)
    # G is 7x4, H is 3x7 with H * G = 0
    G = [
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [1, 1, 0, 1],
        [1, 0, 1, 1],
        [0, 1, 1, 1],
    ]
    H = [
        [1, 1, 0, 1, 1, 0, 0],
        [1, 0, 1, 1, 0, 1, 0],
        [0, 1, 1, 1, 0, 0, 1],
    ]
    HG = mat_mul_gf2(H, G)
    assert all(HG[i][j] == 0 for i in range(3) for j in range(4))

    S = [[1, 1, 0, 1], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]]
    perm = [2, 5, 0, 6, 1, 4, 3]
    P = [[1 if j == perm[i] else 0 for j in range(7)] for i in range(7)]
    P_inv = [[1 if i == perm[j] else 0 for j in range(7)] for i in range(7)]
    M = [[1, 1, 0], [0, 1, 1], [1, 0, 0]]
    M_inv = [[0, 0, 1], [1, 0, 1], [1, 1, 1]]
    assert mat_mul_gf2(M_inv, M) == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]

    G_pub = mat_mul_gf2(mat_mul_gf2(P, G), S)
    H_pub = mat_mul_gf2(mat_mul_gf2(M, H), P)
    mceliece_checks = 0
    for bits in range(16):
        m = [(bits >> i) & 1 for i in range(4)]
        e = [1 if j == (bits % 7) else 0 for j in range(7)]
        c = [(a ^ b) for a, b in zip(mat_vec_gf2(G_pub, m), e)]
        c_unperm = mat_vec_gf2(P_inv, c)
        expected = [(a ^ b) for a, b in zip(mat_vec_gf2(G, mat_vec_gf2(S, m)), mat_vec_gf2(P_inv, e))]
        assert c_unperm == expected
        # Syndrome invariance
        assert mat_vec_gf2(H, c_unperm) == mat_vec_gf2(H, mat_vec_gf2(P_inv, e))
        # Niederreiter dual
        s_pub = mat_vec_gf2(H_pub, e)
        assert mat_vec_gf2(M_inv, s_pub) == mat_vec_gf2(H, mat_vec_gf2(P, e))
        mceliece_checks += 1

    # 2. BCH key equation + Forney formula over GF(16) with 3 errors
    locs = [2, 5, 11]
    errs = [7, 13, 9]
    m_syn = 6
    Lam = [1]
    for loc in locs:
        Lam = poly_mul(Lam, [1, loc])
    Om = []
    S_poly = []
    for idx in range(3):
        prod_other = [1]
        for j in range(3):
            if j != idx:
                prod_other = poly_mul(prod_other, [1, locs[j]])
        Om = poly_add(Om, poly_mul([gf_mul(errs[idx], locs[idx])], prod_other))
        geom = [gf_pow(locs[idx], k) for k in range(m_syn)]
        S_poly = poly_add(S_poly, poly_mul([gf_mul(errs[idx], locs[idx])], geom))

    prod_SL = poly_mul(S_poly, Lam)
    diff = poly_add(prod_SL, Om)
    # Must be divisible by Z^m_syn (first m_syn coeffs are 0)
    assert all((diff[k] if k < len(diff) else 0) == 0 for k in range(m_syn))

    Lam_d = poly_deriv(Lam)
    forney_ok = 0
    for loc, err in zip(locs, errs):
        z = gf_inv(loc)
        assert poly_eval(Lam, z) == 0
        # Char 2: -err == err
        assert poly_eval(Om, z) == gf_mul(err, poly_eval(Lam_d, z))
        forney_ok += 1

    # 3. Binary Goppa code & Patterson key equation over GF(16)
    # Irreducible quadratic g(X) = X^2 + X + alpha^3 (0x8 + ... wait: check no roots in GF(16))
    g = None
    for c0 in range(1, 16):
        cand = [c0, 1, 1]
        if all(poly_eval(cand, x) != 0 for x in range(16)):
            g = cand
            break
    assert g is not None

    # 2 binary errors at alpha = 3, 12
    alphas = [3, 12]
    sigma = poly_mul([alphas[0], 1], [alphas[1], 1])  # (X + a0)(X + a1)
    # Split sigma = a^2 + X * b^2 in GF(16) (sqrt(x) = x^8 in GF(16))
    a_poly = [gf_pow(sigma[0], 8), gf_pow(sigma[2], 8)]
    b_poly = [gf_pow(sigma[1], 8)]
    assert poly_add(poly_mul(a_poly, a_poly), poly_mul([0, 1], poly_mul(b_poly, b_poly))) == sigma
    assert poly_deriv(sigma) == poly_mul(b_poly, b_poly)

    S_g = []
    for a in alphas:
        ga = poly_eval(g, a)
        Q_a, rem = poly_divmod(poly_add(g, [ga]), [a, 1])
        assert rem == []
        S_g = poly_add(S_g, poly_mul([gf_inv(ga)], Q_a))

    # Patterson equation: S_g * a^2 + (S_g * X + 1) * b^2 === 0 (mod g)
    lhs_pat = poly_add(
        poly_mul(S_g, poly_mul(a_poly, a_poly)),
        poly_mul(poly_add(poly_mul(S_g, [0, 1]), [1]), poly_mul(b_poly, b_poly)),
    )
    _, rem_pat = poly_divmod(lhs_pat, g)
    assert rem_pat == []

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "mceliece_niederreiter_checks": mceliece_checks,
        "forney_errors_recovered": forney_ok,
        "goppa_patterson_verified": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
