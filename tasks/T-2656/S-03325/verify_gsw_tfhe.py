#!/usr/bin/env python3
"""Pure-Python stdlib verifier for GSWAndTFHE (Library #111)."""
import json
import time


def mat_mul(A, B, q):
    r, m, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) % q for j in range(c)] for i in range(r)]


def mat_vec(A, v, q):
    return [sum(A[i][j] * v[j] for j in range(len(v))) % q for i in range(len(A))]


def vec_mat(u, A, q):
    return [sum(u[i] * A[i][j] for i in range(len(u))) % q for j in range(len(A[0]))]


def dot(u, v, q):
    return sum(a * b for a, b in zip(u, v)) % q


def bit_decomp_vec(vec, ell):
    """Base-2 gadget decomposition u such that u * G = vec."""
    out = []
    for val in vec:
        for b in range(ell):
            out.append((val >> b) & 1)
    return out


def bit_decomp_mat(M, ell):
    return [bit_decomp_vec(row, ell) for row in M]


def main():
    t0 = time.perf_counter()

    # 1. GSW (CRYPTO 2013) over Z_q with q = 1024 (ell = 10), n = 3, N = n * ell = 30
    ell = 10
    q = 1 << ell
    n = 3
    N = n * ell
    # Gadget matrix G (N x n): block diagonal of [1, 2, 4, ..., 512]^T
    G = [[0] * n for _ in range(N)]
    for col in range(n):
        for b in range(ell):
            G[col * ell + b][col] = 1 << b

    v = [1, 137, 509]  # secret vector (v[0] = 1)
    Gv = mat_vec(G, v, q)

    def make_gsw(mu, seed):
        # Construct C with C * v = mu * G * v + e (small noise e in {-1, 0, 1})
        C = [[0] * n for _ in range(N)]
        e = [((i + seed) % 3) - 1 for i in range(N)]
        for i in range(N):
            c1 = (i * 37 + seed * 19 + 5) % q
            c2 = (i * 53 + seed * 29 + 11) % q
            target = (mu * Gv[i] + e[i]) % q
            c0 = (target - c1 * v[1] - c2 * v[2]) % q
            C[i] = [c0, c1, c2]
        assert mat_vec(C, v, q) == [(mu * Gv[i] + e[i]) % q for i in range(N)]
        return C, e

    # Verify GSW Add, Asymmetric Mul, and Universal NAND for all 4 bit pairs (mu1, mu2) in {0,1}^2
    gsw_nand_checks = 0
    for mu1 in (0, 1):
        for mu2 in (0, 1):
            C1, e1 = make_gsw(mu1, 1 + mu1)
            C2, e2 = make_gsw(mu2, 5 + mu2)
            D1 = bit_decomp_mat(C1, ell)
            assert mat_mul(D1, G, q) == C1
            # Asymmetric mul: D1 * C2
            C_mul = mat_mul(D1, C2, q)
            D1_e2 = mat_vec(D1, e2, q)
            expected_mul = [(mu2 * mu1 * Gv[i] + mu2 * e1[i] + D1_e2[i]) % q for i in range(N)]
            assert mat_vec(C_mul, v, q) == expected_mul
            # Universal NAND: G - D1 * C2
            C_nand = [[(G[i][j] - C_mul[i][j]) % q for j in range(n)] for i in range(N)]
            nand_bit = 1 - (mu1 & mu2)
            expected_nand = [(nand_bit * Gv[i] - (mu2 * e1[i] + D1_e2[i])) % q for i in range(N)]
            assert mat_vec(C_nand, v, q) == expected_nand
            gsw_nand_checks += 1

    # 2. TFHE External Product & CMux over Z_q
    def make_lwe(m, e_val, seed):
        c1 = (seed * 41 + 3) % q
        c2 = (seed * 67 + 7) % q
        c0 = (m + e_val - c1 * v[1] - c2 * v[2]) % q
        return [c0, c1, c2]

    d0 = make_lwe(100, 1, 11)
    d1 = make_lwe(300, -1, 22)
    diff = [(d1[j] - d0[j]) % q for j in range(n)]
    u_dec = bit_decomp_vec(diff, ell)
    assert vec_mat(u_dec, G, q) == diff
    for b in (0, 1):
        Cb, eC = make_gsw(b, 33 + b)
        ext = vec_mat(u_dec, Cb, q)
        cmux = [(d0[j] + ext[j]) % q for j in range(n)]
        lhs = dot(cmux, v, q)
        rhs = ((300 if b else 100) + ((-1 if b else 1) + dot(u_dec, eC, q))) % q
        assert lhs == rhs

    # 3. TFHE Blind Rotation negacyclic anti-periodicity mod p = 257 (N = 8, omega = 2^16 = 241? Find 16th root: 3^16 mod 257)
    p_ntt = 257
    N_rot = 8
    omega = pow(3, (p_ntt - 1) // (2 * N_rot), p_ntt)
    assert pow(omega, N_rot, p_ntt) == p_ntt - 1
    T_poly = [5, 11, 17, 23, 29, 31, 37, 41]
    eval_T = sum(T_poly[i] * pow(omega, i, p_ntt) for i in range(N_rot)) % p_ntt
    for a in range(N_rot):
        assert (pow(omega, a + N_rot, p_ntt) * eval_T) % p_ntt == (-pow(omega, a, p_ntt) * eval_T) % p_ntt

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "gsw_nand_all_4_ok": gsw_nand_checks == 4,
        "tfhe_cmux_both_bits_ok": True,
        "tfhe_blind_rotation_antiperiodic_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
