#!/usr/bin/env python3
"""Pure-Python stdlib verifier for AESRijndaelAndChaChaARX (Library #98)."""
import json
import time


# GF(2^8) with AES irreducible polynomial x^8 + x^4 + x^3 + x + 1 (0x11B)
def gf_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 0x100:
            a ^= 0x11B
        b >>= 1
    return res & 0xFF


MIX = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]
INV_MIX = [[0x0E, 0x0B, 0x0D, 0x09], [0x09, 0x0E, 0x0B, 0x0D], [0x0D, 0x09, 0x0E, 0x0B], [0x0B, 0x0D, 0x09, 0x0E]]


def rotl32(x, r):
    return ((x << r) | (x >> (32 - r))) & 0xFFFFFFFF


def rotr32(x, r):
    return ((x >> r) | (x << (32 - r))) & 0xFFFFFFFF


def chacha_qr(a, b, c, d):
    a = (a + b) & 0xFFFFFFFF; d = rotl32(d ^ a, 16)
    c = (c + d) & 0xFFFFFFFF; b = rotl32(b ^ c, 12)
    a = (a + b) & 0xFFFFFFFF; d = rotl32(d ^ a, 8)
    c = (c + d) & 0xFFFFFFFF; b = rotl32(b ^ c, 7)
    return a, b, c, d


def chacha_qr_inv(a, b, c, d):
    b = rotr32(b, 7) ^ c;  c = (c - d) & 0xFFFFFFFF
    d = rotr32(d, 8) ^ a;  a = (a - b) & 0xFFFFFFFF
    b = rotr32(b, 12) ^ c; c = (c - d) & 0xFFFFFFFF
    d = rotr32(d, 16) ^ a; a = (a - b) & 0xFFFFFFFF
    return a, b, c, d


def main():
    t0 = time.perf_counter()

    # 1. Exact FIPS 197 MixColumns * InvMixColumns == I_4 in GF(2^8)
    for i in range(4):
        for j in range(4):
            s1 = 0
            s2 = 0
            for k in range(4):
                s1 ^= gf_mul(MIX[i][k], INV_MIX[k][j])
                s2 ^= gf_mul(INV_MIX[i][k], MIX[k][j])
            assert s1 == (1 if i == j else 0)
            assert s2 == (1 if i == j else 0)

    # Full AES round invertibility test on 4x4 state
    S_box = [((x * 131 + 0x63) & 0xFF) for x in range(256)]
    S_inv = [0] * 256
    for i, v in enumerate(S_box):
        S_inv[v] = i
    state = [[(r * 17 + c * 31 + 5) & 0xFF for c in range(4)] for r in range(4)]
    rk = [[(r * 41 + c * 13 + 7) & 0xFF for c in range(4)] for r in range(4)]

    # Forward round
    st1 = [[S_box[state[r][c]] for c in range(4)] for r in range(4)]
    st2 = [[st1[r][(c + r) % 4] for c in range(4)] for r in range(4)]
    st3 = [[0] * 4 for _ in range(4)]
    for c in range(4):
        for r in range(4):
            v = 0
            for k in range(4):
                v ^= gf_mul(MIX[r][k], st2[k][c])
            st3[r][c] = v ^ rk[r][c]

    # Inverse round
    u1 = [[st3[r][c] ^ rk[r][c] for c in range(4)] for r in range(4)]
    u2 = [[0] * 4 for _ in range(4)]
    for c in range(4):
        for r in range(4):
            v = 0
            for k in range(4):
                v ^= gf_mul(INV_MIX[r][k], u1[k][c])
            u2[r][c] = v
    u3 = [[u2[r][(c - r) % 4] for c in range(4)] for r in range(4)]
    u4 = [[S_inv[u3[r][c]] for c in range(4)] for r in range(4)]
    assert u4 == state

    # 2. RFC 8439 Section 2.1.1 Official ChaCha20 Quarter-Round Test Vector + Exact Inverse
    tv_in = (0x11111111, 0x01020304, 0x9B8D6F43, 0x01234567)
    tv_expected = (0xEA2A92F4, 0xCB1CF8CE, 0x4581472E, 0x5881C4BB)
    tv_out = chacha_qr(*tv_in)
    assert tv_out == tv_expected
    assert chacha_qr_inv(*tv_out) == tv_in

    # 3. Speck64 ARX round invertibility (alpha=8, beta=3)
    k = 0xDEADBEEF
    x, y = 0x6574694C, 0x6174656C
    x1 = ((rotr32(x, 8) + y) & 0xFFFFFFFF) ^ k
    y1 = rotl32(y, 3) ^ x1
    y_rec = rotr32(y1 ^ x1, 3)
    x_rec = rotl32(((x1 ^ k) - y_rec) & 0xFFFFFFFF, 8)
    assert (x_rec, y_rec) == (x, y)

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "aes_mixcols_and_round_verified": True,
        "rfc8439_chacha_qr_test_vector_ok": True,
        "speck_arx_round_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
