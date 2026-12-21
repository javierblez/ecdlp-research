#!/usr/bin/env python3
"""Pure-Python stdlib verifier for YaoHalfGatesAndHQC (Library #93)."""
import hashlib
import json
import time


def H128(x: int) -> int:
    return int.from_bytes(hashlib.sha256(x.to_bytes(16, "big")).digest()[:16], "big")


def poly_mul_circulant(a, b, n):
    out = [0] * n
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[(i + j) % n] ^= 1
    return out


def vec_xor(a, b):
    return [x ^ y for x, y in zip(a, b)]


def main():
    t0 = time.perf_counter()

    # 1. Yao Free-XOR & Half-Gates (EUROCRYPT 2015) over 128-bit wire labels
    Delta = 0xDEADBEEFCAFEBABE1337C0DE8BADF00D
    A0 = 0x112233445566778899AABBCCDDEEFF00
    B0 = 0x0102030405060708090A0B0C0D0E0F10

    def wlabel(W0, bit):
        return W0 ^ (Delta if bit else 0)

    # Free-XOR (4/4 cases)
    for a in (0, 1):
        for b in (0, 1):
            assert (wlabel(A0, a) ^ wlabel(B0, b)) == wlabel(A0 ^ B0, a ^ b)

    # Half-Gates AND (8/8 exhaustive over a, b, r) with ONLY 2 ciphertexts T_G, T_E
    hg_checks = 0
    for r in (0, 1):
        T_G = H128(A0) ^ H128(A0 ^ Delta) ^ (Delta if r else 0)
        T_E = H128(B0) ^ H128(B0 ^ Delta) ^ A0
        for a in (0, 1):
            for b in (0, 1):
                Wa = wlabel(A0, a)
                b_pub = b ^ r
                Wb_pub = wlabel(B0, b_pub)
                W_G = H128(Wa) ^ (T_G if a else 0)
                W_E = H128(Wb_pub) ^ ((T_E ^ Wa) if b_pub else 0)
                W_C = W_G ^ W_E
                expected = wlabel(H128(A0) ^ H128(B0), a & b)
                assert W_C == expected
                hg_checks += 1

    # 2. HQC (NIST PQC 2025) over GF(2)[X] / (X^n - 1), n = 31 (with 5-rep code d = 31 > 2*15)
    n = 31
    h = [(i * 7 + 3) & 1 for i in range(n)]
    # Low-weight secrets x, y (weight 2 each) and ephemeral r1, r2, e (weight 2, 2, 1)
    def sparse(idxs):
        v = [0] * n
        for idx in idxs:
            v[idx % n] = 1
        return v

    x = sparse([1, 14])
    y = sparse([3, 21])
    s = vec_xor(x, poly_mul_circulant(h, y, n))

    # Repetition code of length 31: C = {all-0, all-1}, min distance = 31 > 2 * 15
    hqc_trials = 0
    for trial in range(10):
        m_bit = trial & 1
        m_code = [m_bit] * n
        r1 = sparse([trial, trial + 5])
        r2 = sparse([trial + 2, trial + 11])
        e = sparse([trial + 17])
        u = vec_xor(r1, poly_mul_circulant(h, r2, n))
        v = vec_xor(vec_xor(m_code, poly_mul_circulant(s, r2, n)), e)
        dec_noisy = vec_xor(v, poly_mul_circulant(u, y, n))
        expected_noise = vec_xor(vec_xor(poly_mul_circulant(x, r2, n), poly_mul_circulant(r1, y, n)), e)
        assert dec_noisy == vec_xor(m_code, expected_noise)
        # Weight bound: w(x)*w(r2) + w(r1)*w(y) + w(e) <= 2*2 + 2*2 + 1 = 9 <= 15
        assert sum(expected_noise) <= 9
        decoded_bit = 1 if sum(dec_noisy) > n // 2 else 0
        assert decoded_bit == m_bit
        hqc_trials += 1

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "halfgates_exhaustive_8": hg_checks,
        "hqc_n": n,
        "hqc_trials_decoded": hqc_trials,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
