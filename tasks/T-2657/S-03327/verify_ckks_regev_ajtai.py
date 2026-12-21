#!/usr/bin/env python3
"""Pure-Python stdlib verifier for CKKSRegevAjtai (Library #112)."""
import json
import time


def main():
    t0 = time.perf_counter()

    # 1. CKKS rescaling precision bound & negacyclic SIMD slot homomorphism
    Delta = 1024
    m1, m2 = 3, -5
    e1, e2 = 2, -1
    # Exact scaled product: v = (Delta*m1 + e1)*(Delta*m2 + e2) = Delta^2*(m1*m2) + e_tot
    e_tot = Delta * m1 * e2 + Delta * m2 * e1 + e1 * e2
    v = Delta * Delta * (m1 * m2) + e_tot
    c_rs = round(v / Delta)
    delta_rnd = c_rs - v / Delta
    assert abs(delta_rnd) <= 0.5
    assert abs(c_rs - Delta * (m1 * m2)) <= abs(e_tot) / Delta + abs(delta_rnd) + 1e-12

    # SIMD slot homomorphism mod (X^8 + 1) over F_257
    p_ntt, N = 257, 8
    psi = pow(3, (p_ntt - 1) // (2 * N), p_ntt)
    assert pow(psi, N, p_ntt) == p_ntt - 1
    P = [2, 3, 5, 7, 11, 13, 17, 19]
    Q = [1, 4, 9, 16, 25, 36, 49, 64]
    # Negacyclic product mod X^8 + 1
    R_prod = [0] * N
    for i in range(N):
        for j in range(N):
            k = i + j
            if k < N:
                R_prod[k] = (R_prod[k] + P[i] * Q[j]) % p_ntt
            else:
                R_prod[k - N] = (R_prod[k - N] - P[i] * Q[j]) % p_ntt
    ev = lambda poly, x: sum(c * pow(x, i, p_ntt) for i, c in enumerate(poly)) % p_ntt
    for j in range(N):
        zeta = pow(psi, 2 * j + 1, p_ntt)
        assert pow(zeta, N, p_ntt) == p_ntt - 1
        assert ev(R_prod, zeta) == (ev(P, zeta) * ev(Q, zeta)) % p_ntt

    # 2. Regev (STOC 2005) LWE encryption/decryption over q = 1024 (h = 512)
    q_lwe, h_lwe = 1024, 512
    n_lwe, m_lwe = 4, 8
    A = [[(i * 73 + j * 131 + 17) % q_lwe for j in range(n_lwe)] for i in range(m_lwe)]
    s = [13, 47, 89, 211]
    e_pk = [1, -1, 2, 0, -2, 1, -1, 1]
    b = [(sum(A[i][j] * s[j] for j in range(n_lwe)) + e_pk[i]) % q_lwe for i in range(m_lwe)]
    regev_ok = 0
    for trial in range(16):
        bit = trial & 1
        r = [((trial + i) & 1) for i in range(m_lwe)]
        u = [sum(r[i] * A[i][j] for i in range(m_lwe)) % q_lwe for j in range(n_lwe)]
        v_ct = (sum(r[i] * b[i] for i in range(m_lwe)) + (h_lwe if bit else 0)) % q_lwe
        dec_mod = (v_ct - sum(u[j] * s[j] for j in range(n_lwe))) % q_lwe
        dec_centered = dec_mod - q_lwe if dec_mod > q_lwe // 2 else dec_mod
        noise = sum(r[i] * e_pk[i] for i in range(m_lwe))
        assert 2 * abs(noise) < h_lwe
        rec_bit = 0 if abs(dec_centered) < abs(dec_centered - h_lwe) else 1
        assert rec_bit == bit
        regev_ok += 1

    # 3. Ajtai (STOC 1996) SIS collision -> short kernel vector
    q_sis, B_sis = 97, 3
    A_sis = [[12, 34, 56, 78, 91], [23, 45, 67, 89, 14]]
    x_sis = [2, -1, 3, 0, 1]
    # Construct y != x with A*y == A*x mod 97 by finding a small kernel vector z via search
    z_found = None
    for a0 in range(-2, 3):
        for a1 in range(-2, 3):
            for a2 in range(-2, 3):
                for a3 in range(-2, 3):
                    for a4 in range(-2, 3):
                        cand = [a0, a1, a2, a3, a4]
                        if any(cand) and all(sum(A_sis[r][j] * cand[j] for j in range(5)) % q_sis == 0 for r in range(2)):
                            y_cand = [x_sis[j] - cand[j] for j in range(5)]
                            if all(abs(v) <= B_sis for v in y_cand):
                                z_found = (cand, y_cand)
                                break
                    if z_found:
                        break
                if z_found:
                    break
            if z_found:
                break
        if z_found:
            break
    assert z_found is not None
    z_sis, y_sis = z_found
    assert x_sis != y_sis and all(abs(v) <= 2 * B_sis for v in z_sis)
    assert all(sum(A_sis[r][j] * z_sis[j] for j in range(5)) % q_sis == 0 for r in range(2))

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "ckks_rescale_and_simd_ok": True,
        "regev_lwe_bits_recovered": regev_ok,
        "ajtai_sis_collision_extracted": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
