#!/usr/bin/env python3
"""Pure-Python stdlib verifier for AsmuthBloomBlakleySaber (Library #107)."""
import json
import math
import time


def main():
    t0 = time.perf_counter()

    # 1. Asmuth-Bloom (3, 5) CRT secret sharing: p = 83, m = [103, 107, 109, 113, 127]
    p = 83
    ms = [103, 107, 109, 113, 127]
    # Check threshold condition: p * m_4 * m_5 < m_1 * m_2 * m_3
    assert p * ms[3] * ms[4] < ms[0] * ms[1] * ms[2]
    secret = 73
    alpha = 4201
    y = secret + alpha * p
    shares = [y % m for m in ms]

    # Reconstruct from subset {0, 2, 4} via CRT
    sub = [0, 2, 4]
    M_T = math.prod(ms[i] for i in sub)
    assert y < M_T
    y_rec = 0
    for i in sub:
        Mi = M_T // ms[i]
        inv = pow(Mi, -1, ms[i])
        y_rec = (y_rec + shares[i] * Mi * inv) % M_T
    assert y_rec == y and y_rec % p == secret

    # Sub-threshold (2 shares {0, 1}) shift invariance
    M_bad = ms[0] * ms[1]
    for k in range(1, 6):
        y_shift = y + k * M_bad
        assert y_shift % ms[0] == shares[0] and y_shift % ms[1] == shares[1]

    # 2. Blakley (3, 3) hyperplane secret sharing over F_251 + 2-hyperplane perfect secrecy
    P_MOD = 251
    x_sec = [77, 134, 209]
    A = [[1, 2, 3], [2, 5, 7], [1, 4, 9]]
    # Verify det(A) != 0 mod 251
    detA = (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1]) - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0]) + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])) % P_MOD
    assert detA != 0
    b = [sum(A[i][j] * x_sec[j] for j in range(3)) % P_MOD for i in range(3)]
    # Kernel of first 2 rows A_sub = A[:2]: cross product of row0 and row1!
    v_ker = [
        (A[0][1] * A[1][2] - A[0][2] * A[1][1]) % P_MOD,
        (A[0][2] * A[1][0] - A[0][0] * A[1][2]) % P_MOD,
        (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % P_MOD,
    ]
    assert v_ker[0] != 0
    assert all(sum(A[i][j] * v_ker[j] for j in range(3)) % P_MOD == 0 for i in range(2))
    inv_v0 = pow(v_ker[0], P_MOD - 2, P_MOD)
    # Every candidate secret s' in F_251 matches the 2 sub-threshold hyperplanes!
    for s_cand in [0, 1, 77, 123, 250]:
        lam = ((s_cand - x_sec[0]) * inv_v0) % P_MOD
        x_alt = [(x_sec[j] + lam * v_ker[j]) % P_MOD for j in range(3)]
        assert x_alt[0] == s_cand
        assert all(sum(A[i][j] * x_alt[j] for j in range(3)) % P_MOD == b[i] for i in range(2))

    # 3. FrodoKEM Matrix-LWE noise decomposition (mod 2^15) & SABER LWR rounding (q=2^13 -> p=2^10, h=4)
    Q_FRODO = 1 << 15
    mat_mul = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) % Q_FRODO for j in range(len(Y[0]))] for i in range(len(X))]
    mat_add = lambda X, Y: [[(X[i][j] + Y[i][j]) % Q_FRODO for j in range(len(X[0]))] for i in range(len(X))]
    mat_sub = lambda X, Y: [[(X[i][j] - Y[i][j]) % Q_FRODO for j in range(len(X[0]))] for i in range(len(X))]
    Am = [[(i * 131 + j * 73 + 5) % Q_FRODO for j in range(4)] for i in range(4)]
    Sm = [[(i + 2 * j) % 3 - 1 for j in range(2)] for i in range(4)]
    Em = [[(i * j + 1) % 3 - 1 for j in range(2)] for i in range(4)]
    Spm = [[(i + j) % 3 - 1 for j in range(4)] for i in range(2)]
    Epm = [[(2 * i + j) % 3 - 1 for j in range(4)] for i in range(2)]
    Eppm = [[1, -1], [0, 1]]
    Menc = [[0, Q_FRODO // 2], [Q_FRODO // 2, 0]]
    Bm = mat_add(mat_mul(Am, Sm), Em)
    Um = mat_add(mat_mul(Spm, Am), Epm)
    Vm = mat_add(mat_add(mat_mul(Spm, Bm), Eppm), Menc)
    lhs_f = mat_sub(Vm, mat_mul(Um, Sm))
    rhs_f = mat_add(Menc, mat_add(mat_sub(mat_mul(Spm, Em), mat_mul(Epm, Sm)), Eppm))
    assert lhs_f == rhs_f

    # SABER LWR rounding: q = 8192 (2^13) -> p = 1024 (2^10), d = 8, h = 4
    h_saber = 4
    for x in range(-100, 100):
        r = (x + h_saber) // (2 * h_saber)
        err = (2 * h_saber) * r - x
        assert -h_saber < err <= h_saber

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "asmuth_bloom_reconstructed": y_rec % p == secret,
        "blakley_perfect_secrecy_ok": True,
        "frodokem_and_saber_lwr_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
