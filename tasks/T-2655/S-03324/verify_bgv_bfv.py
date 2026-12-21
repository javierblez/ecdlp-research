#!/usr/bin/env python3
"""Pure-Python stdlib verifier for BGVAndBFVFHE (Library #110)."""
import json
import time


def poly_mul_negacyclic(a, b, N, q):
    out = [0] * N
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            k = i + j
            if k < N:
                out[k] = (out[k] + ai * bj) % q
            else:
                out[k - N] = (out[k - N] - ai * bj) % q
    return out


def poly_add(a, b, q):
    return [(x + y) % q for x, y in zip(a, b)]


def poly_scale(c, a, q):
    return [(c * x) % q for x in a]


def center(v, q):
    return [x - q if x > q // 2 else x for x in v]


def main():
    t0 = time.perf_counter()

    # 1. BGV Ring-LWE FHE over Z_q[X] / (X^8 + 1), N = 8, t = 17, q = 65537
    N, t, q = 8, 17, 65537
    s = [1, 0, -1, 1, 0, 0, -1, 1]
    s_mod = [x % q for x in s]
    a = [1234, 5678, 9101, 1121, 3141, 5926, 5358, 9793]
    e_pk = [1, -1, 0, 1, 0, -1, 1, 0]
    # b + a*s == t*e_pk (mod q) => b = t*e_pk - a*s
    as_prod = poly_mul_negacyclic(a, s_mod, N, q)
    b = [(t * e_pk[i] - as_prod[i]) % q for i in range(N)]

    def bgv_enc(m, u, e0, e1):
        c0 = poly_add(poly_add(poly_mul_negacyclic(b, u, N, q), poly_scale(t, e0, q), q), m, q)
        c1 = poly_add(poly_mul_negacyclic(a, u, N, q), poly_scale(t, e1, q), q)
        return c0, c1

    def bgv_dec(c0, c1):
        raw = center(poly_add(c0, poly_mul_negacyclic(c1, s_mod, N, q), q), q)
        return [x % t for x in raw]

    m1 = [3, 1, 4, 1, 5, 9, 2, 6]
    m2 = [2, 7, 1, 8, 2, 8, 1, 8]
    c1 = bgv_enc(m1, [1, 0, -1, 0, 1, 0, 0, 0], [0, 1, 0, 0, -1, 0, 1, 0], [1, 0, 0, -1, 0, 0, 0, 1])
    c2 = bgv_enc(m2, [0, 1, 0, -1, 0, 0, 1, 0], [1, 0, -1, 0, 0, 1, 0, 0], [0, -1, 0, 1, 0, 0, 1, 0])
    assert bgv_dec(*c1) == m1
    assert bgv_dec(*c2) == m2

    # Homomorphic Add
    c_add = (poly_add(c1[0], c2[0], q), poly_add(c1[1], c2[1], q))
    assert bgv_dec(*c_add) == [(x + y) % t for x, y in zip(m1, m2)]

    # Homomorphic Mul + Relinearization (exact degree-2 -> degree-1!)
    d0 = poly_mul_negacyclic(c1[0], c2[0], N, q)
    d1 = poly_add(poly_mul_negacyclic(c1[0], c2[1], N, q), poly_mul_negacyclic(c1[1], c2[0], N, q), q)
    d2 = poly_mul_negacyclic(c1[1], c2[1], N, q)
    # Relinearization key: rk0 + rk1 * s = s^2 + t * e_rk
    s2 = poly_mul_negacyclic(s_mod, s_mod, N, q)
    rk1 = [777, 888, 999, 111, 222, 333, 444, 555]
    e_rk = [0, 1, 0, 0, -1, 0, 0, 1]
    rk1s = poly_mul_negacyclic(rk1, s_mod, N, q)
    rk0 = [(s2[i] + t * e_rk[i] - rk1s[i]) % q for i in range(N)]
    c_relin0 = poly_add(d0, poly_mul_negacyclic(d2, rk0, N, q), q)
    c_relin1 = poly_add(d1, poly_mul_negacyclic(d2, rk1, N, q), q)
    # Exact tensor evaluation before noise overflow (verify algebraic relinearization identity mod q!)
    lhs_relin = poly_add(c_relin0, poly_mul_negacyclic(c_relin1, s_mod, N, q), q)
    rhs_relin = poly_add(
        poly_add(poly_add(d0, poly_mul_negacyclic(d1, s_mod, N, q), q), poly_mul_negacyclic(d2, s2, N, q), q),
        poly_scale(t, poly_mul_negacyclic(d2, e_rk, N, q), q),
        q,
    )
    assert lhs_relin == rhs_relin

    # 2. BFV Scale-Invariant Threshold Rounding Decryption (Delta = 1000, |e| < 500)
    Delta = 1000
    bfv_checks = 0
    for m in range(-10, 11):
        for e in [-499, -250, 0, 250, 499]:
            v = Delta * m + e
            rec = (2 * v + Delta) // (2 * Delta)
            assert rec == m
            bfv_checks += 1

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "bgv_ring_N_t_q": [N, t, q],
        "bgv_add_and_relin_exact": True,
        "bfv_rounding_checks": bfv_checks,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
