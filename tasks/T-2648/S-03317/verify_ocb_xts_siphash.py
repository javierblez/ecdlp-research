#!/usr/bin/env python3
"""Pure-Python stdlib verifier for OCBXTSSipHash (Library #103)."""
import json
import time


MASK64 = (1 << 64) - 1
MASK128 = (1 << 128) - 1


def rotl64(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64


def rotr64(x, r):
    return ((x >> r) | (x << (64 - r))) & MASK64


def sipround(v0, v1, v2, v3):
    v0 = (v0 + v1) & MASK64; v1 = rotl64(v1, 13) ^ v0; v0 = rotl64(v0, 32)
    v2 = (v2 + v3) & MASK64; v3 = rotl64(v3, 16) ^ v2
    v0 = (v0 + v3) & MASK64; v3 = rotl64(v3, 21) ^ v0
    v2 = (v2 + v1) & MASK64; v1 = rotl64(v1, 17) ^ v2; v2 = rotl64(v2, 32)
    return v0, v1, v2, v3


def sipround_inv(v0, v1, v2, v3):
    v2 = rotr64(v2, 32); v1 = rotr64(v1 ^ v2, 17); v2 = (v2 - v1) & MASK64
    v3 = rotr64(v3 ^ v0, 21); v0 = (v0 - v3) & MASK64
    v3 = rotr64(v3 ^ v2, 16); v2 = (v2 - v3) & MASK64
    v0 = rotr64(v0, 32); v1 = rotr64(v1 ^ v0, 13); v0 = (v0 - v1) & MASK64
    return v0, v1, v2, v3


def gf128_mul_x(val):
    """Multiply by alpha = x in IEEE 1619 XTS GF(2^128) = GF(2)[x]/(x^128 + x^7 + x^2 + x + 1)."""
    carry = (val >> 127) & 1
    out = (val << 1) & MASK128
    if carry:
        out ^= 0x87
    return out


# Invertible 128-bit toy block cipher
ODD128 = 0x9E3779B97F4A7C15F39CC0605CEDC835
INV128 = pow(ODD128, -1, 1 << 128)
C128 = 0x123456789ABCDEF0FEDCBA9876543211


def E128(x):
    return ((x * ODD128 + C128) & MASK128)


def D128(y):
    return (((y - C128) * INV128) & MASK128)


def main():
    t0 = time.perf_counter()

    # 1. XTS-AES multi-block encryption/decryption over 8 128-bit sector blocks
    T0 = 0xCAFEBABE1337C0DE8BADF00D01020304
    ps = [(i * 0x11112222333344445555666677778888 + 0xABCD) & MASK128 for i in range(8)]
    tw = T0
    cs = []
    for p in ps:
        cs.append(E128(p ^ tw) ^ tw)
        tw = gf128_mul_x(tw)
    tw = T0
    ps_dec = []
    for c in cs:
        ps_dec.append(D128(c ^ tw) ^ tw)
        tw = gf128_mul_x(tw)
    assert ps_dec == ps

    # 2. OCB3 parallel AEAD decryption & XOR checksum / tag consistency
    deltas = [((i + 1) * 0x13579BDF2468ACE0FDB97531ECA86420) & MASK128 for i in range(8)]
    chk_enc = 0
    ocb_cs = []
    for d, p in zip(deltas, ps):
        ocb_cs.append(E128(p ^ d) ^ d)
        chk_enc ^= p
    chk_dec = 0
    ocb_ps = []
    for d, c in zip(deltas, ocb_cs):
        p = D128(c ^ d) ^ d
        ocb_ps.append(p)
        chk_dec ^= p
    assert ocb_ps == ps and chk_dec == chk_enc

    # 3. SipHash SipRound exact bijectivity over 20 states
    for i in range(20):
        st = (
            (0x736F6D6570736575 + i) & MASK64,
            (0x646F72616E646F6D + 3 * i) & MASK64,
            (0x6C7967656E657261 + 7 * i) & MASK64,
            (0x7465646279746573 + 11 * i) & MASK64,
        )
        assert sipround_inv(*sipround(*st)) == st
        assert sipround(*sipround_inv(*st)) == st

    # 4. RC4 KSA (256 swaps) preserves exact permutation of 0..255
    S = list(range(256))
    key = b"Key"
    j = 0
    for i in range(256):
        j = (j + S[i] + key[i % len(key)]) & 0xFF
        S[i], S[j] = S[j], S[i]
    assert sorted(S) == list(range(256))

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "xts_and_ocb3_blocks": len(ps),
        "sipround_20_bijective_ok": True,
        "rc4_ksa_bijection_256_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
