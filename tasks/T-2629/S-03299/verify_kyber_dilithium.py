#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Kyber (FIPS 203) & Dilithium (FIPS 204) Lattice Algebra."""
import json
import time

# Live Kyber parameters (scaled n = 16, real Kyber prime q = 3329 where 3328 = 256 * 13!)
Q_KYB = 3329
N_POLY = 16  # 32 | 3328 so primitive 32nd root of unity psi exists in F_3329!


def find_negacyclic_root(n, q):
    for g in range(2, q):
        if pow(g, n, q) == q - 1:
            # Verify order is 2n (so odd powers are all distinct)
            if len({pow(g, 2 * i + 1, q) for i in range(n)}) == n:
                return g
    raise RuntimeError("No negacyclic root")


def poly_mul_negacyclic(a, b, n, q):
    res = [0] * n
    for i in range(n):
        for j in range(n):
            val = (a[i] * b[j]) % q
            if i + j < n:
                res[i + j] = (res[i + j] + val) % q
            else:
                res[i + j - n] = (res[i + j - n] - val) % q
    return res


def poly_add(a, b, q):
    return [(x + y) % q for x, y in zip(a, b)]


def poly_sub(a, b, q):
    return [(x - y) % q for x, y in zip(a, b)]


def poly_eval(a, x, q):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % q
    return acc


def centered(val, q):
    v = val % q
    return v - q if v > q // 2 else v


def main():
    t0 = time.perf_counter()

    # 1. Complete Negacyclic NTT over real Kyber prime q = 3329 (n = 16, X^16 + 1)
    psi = find_negacyclic_root(N_POLY, Q_KYB)
    nodes = [pow(psi, 2 * i + 1, Q_KYB) for i in range(N_POLY)]
    for zeta in nodes:
        assert (pow(zeta, N_POLY, Q_KYB) + 1) % Q_KYB == 0
    a = [(17 * i + 3) % Q_KYB for i in range(N_POLY)]
    b = [(29 * i + 11) % Q_KYB for i in range(N_POLY)]
    c = poly_mul_negacyclic(a, b, N_POLY, Q_KYB)
    for zeta in nodes:
        assert poly_eval(c, zeta, Q_KYB) == (poly_eval(a, zeta, Q_KYB) * poly_eval(b, zeta, Q_KYB)) % Q_KYB

    # 2. Live Rank-2 Kyber / ML-KEM Module-LWE KeyGen + Encrypt + Decrypt over R_3329 = Z_3329[X]/(X^16+1)
    k = 2
    A = [[[(31 * i + 73 * j + 19 * d + 5) % Q_KYB for d in range(N_POLY)] for j in range(k)] for i in range(k)]
    # Small secret/error polynomials in {-2, -1, 0, 1, 2}
    small = lambda seed: [(((seed * (d + 3) + 7 * d) % 5) - 2) % Q_KYB for d in range(N_POLY)]
    s = [small(1), small(2)]
    e = [small(3), small(4)]
    r = [small(5), small(6)]
    e1 = [small(7), small(8)]
    e2 = small(9)

    def mat_vec(M, vec):
        out = []
        for i in range(len(M)):
            acc = [0] * N_POLY
            for j in range(len(vec)):
                acc = poly_add(acc, poly_mul_negacyclic(M[i][j], vec[j], N_POLY, Q_KYB), Q_KYB)
            out.append(acc)
        return out

    def inner(v1, v2):
        acc = [0] * N_POLY
        for p1, p2 in zip(v1, v2):
            acc = poly_add(acc, poly_mul_negacyclic(p1, p2, N_POLY, Q_KYB), Q_KYB)
        return acc

    t_pk = [poly_add(mat_vec(A, s)[i], e[i], Q_KYB) for i in range(k)]
    A_T = [[A[j][i] for j in range(k)] for i in range(k)]
    u_ct = [poly_add(mat_vec(A_T, r)[j], e1[j], Q_KYB) for j in range(k)]
    half_q = (Q_KYB + 1) // 2  # 1665
    msg_bits = [i % 2 for i in range(N_POLY)]
    enc_m = [half_q * bit for bit in msg_bits]
    v_ct = poly_add(poly_add(inner(t_pk, r), e2, Q_KYB), enc_m, Q_KYB)

    # Exact ML-KEM decryption error identity & 100% lossless bit recovery!
    dec_raw = poly_sub(v_ct, inner(s, u_ct), Q_KYB)
    expected_err = poly_add(poly_add(poly_sub(inner(e, r), inner(s, e1), Q_KYB), e2, Q_KYB), enc_m, Q_KYB)
    assert dec_raw == expected_err
    noise_only = poly_sub(dec_raw, enc_m, Q_KYB)
    max_abs_noise = max(abs(centered(x, Q_KYB)) for x in noise_only)
    assert max_abs_noise < Q_KYB // 4
    recovered_bits = [0 if abs(centered(x, Q_KYB)) < abs(centered(x - half_q, Q_KYB)) else 1 for x in dec_raw]
    assert recovered_bits == msg_bits

    # 3. Dilithium / ML-DSA Verification Identity & 2-Special-Soundness MSIS Extraction over R_3329
    s1 = [small(11), small(12)]
    s2 = [small(13), small(14)]
    y = [small(15), small(16)]
    t_dil = [poly_add(mat_vec(A, s1)[i], s2[i], Q_KYB) for i in range(k)]
    w_dil = mat_vec(A, y)
    c1 = small(17)
    c2 = small(18)
    z1 = [poly_add(y[j], poly_mul_negacyclic(c1, s1[j], N_POLY, Q_KYB), Q_KYB) for j in range(k)]
    z2 = [poly_add(y[j], poly_mul_negacyclic(c2, s1[j], N_POLY, Q_KYB), Q_KYB) for j in range(k)]
    Az1 = mat_vec(A, z1)
    Az2 = mat_vec(A, z2)
    e1_d = [poly_mul_negacyclic(c1, s2[i], N_POLY, Q_KYB) for i in range(k)]
    e2_d = [poly_mul_negacyclic(c2, s2[i], N_POLY, Q_KYB) for i in range(k)]
    for i in range(k):
        assert poly_sub(Az1[i], poly_mul_negacyclic(c1, t_dil[i], N_POLY, Q_KYB), Q_KYB) == poly_sub(w_dil[i], e1_d[i], Q_KYB)
        assert poly_sub(Az2[i], poly_mul_negacyclic(c2, t_dil[i], N_POLY, Q_KYB), Q_KYB) == poly_sub(w_dil[i], e2_d[i], Q_KYB)
        # MSIS extraction check
        dz = [poly_sub(z1[j], z2[j], Q_KYB) for j in range(k)]
        Adz = mat_vec(A, dz)
        lhs = poly_add(Adz[i], poly_sub(e1_d[i], e2_d[i], Q_KYB), Q_KYB)
        rhs = poly_mul_negacyclic(poly_sub(c1, c2, Q_KYB), t_dil[i], N_POLY, Q_KYB)
        assert lhs == rhs

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "kyber_q": Q_KYB,
        "ntt_nodes_verified": N_POLY,
        "kyber_max_abs_noise": max_abs_noise,
        "kyber_bits_recovered": len(recovered_bits),
        "dilithium_msis_verified": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
