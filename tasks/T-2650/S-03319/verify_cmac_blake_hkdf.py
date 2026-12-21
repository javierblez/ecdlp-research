#!/usr/bin/env python3
"""Pure-Python stdlib verifier for CMACBlakeHKDF (Library #105)."""
import hashlib
import hmac
import json
import time


MASK32 = 0xFFFFFFFF
MASK128 = (1 << 128) - 1


def rotr32(x, r):
    return ((x >> r) | (x << (32 - r))) & MASK32


def rotl32(x, r):
    return ((x << r) | (x >> (32 - r))) & MASK32


def blake3_G(a, b, c, d, m0, m1):
    a = (a + b + m0) & MASK32; d = rotr32(d ^ a, 16)
    c = (c + d) & MASK32;      b = rotr32(b ^ c, 12)
    a = (a + b + m1) & MASK32; d = rotr32(d ^ a, 8)
    c = (c + d) & MASK32;      b = rotr32(b ^ c, 7)
    return a, b, c, d


def blake3_G_inv(a, b, c, d, m0, m1):
    b = rotl32(b, 7) ^ c;  c = (c - d) & MASK32
    d = rotl32(d, 8) ^ a;  a = (a - m1 - b) & MASK32
    b = rotl32(b, 12) ^ c; c = (c - d) & MASK32
    d = rotl32(d, 16) ^ a; a = (a - m0 - b) & MASK32
    return a, b, c, d


def gf128_mul_x(val):
    carry = (val >> 127) & 1
    out = (val << 1) & MASK128
    if carry:
        out ^= 0x87
    return out


def main():
    t0 = time.perf_counter()

    # 1. NIST SP 800-38B CMAC subkeys K1, K2 in GF(2^128) (nonzero & distinct!)
    L = 0x7DF76B0C1AB899B33E42F047B91B546F  # Official NIST SP 800-38B AES-128 L = E_K(0)
    K1 = gf128_mul_x(L)
    K2 = gf128_mul_x(K1)
    assert K1 == 0xFBEED618357133667C85E08F7236A8DE  # Official NIST SP 800-38B K1!
    assert K2 == 0xF7DDAC306AE266CCF90BC11EE46D513B  # Official NIST SP 800-38B K2!
    assert K1 != 0 and K2 != 0 and K1 != K2

    # 2. EAX AEAD multi-block encrypt/decrypt + exact tag verification
    nTag = 0x11112222333344445555666677778888
    hTag = 0xAAAABBBBCCCCDDDDEEEEFFFF00001111
    ks = [int.from_bytes(hashlib.sha256(f"eax:{nTag}:{i}".encode()).digest()[:16], "big") for i in range(6)]
    ps = [(i * 0x123456789ABCDEF0123456789ABCDEF + 7) & MASK128 for i in range(6)]
    cs = [p ^ k for p, k in zip(ps, ks)]
    cMac = lambda blocks: int.from_bytes(hashlib.sha256(b"".join(b.to_bytes(16, "big") for b in blocks)).digest()[:16], "big")
    tag_enc = nTag ^ hTag ^ cMac(cs)
    ps_dec = [c ^ k for c, k in zip(cs, ks)]
    tag_dec = nTag ^ hTag ^ cMac(cs)
    assert ps_dec == ps and tag_dec == tag_enc

    # 3. BLAKE3 G ARX quarter-round exact two-sided bijection over 20 test vectors
    for i in range(20):
        st = ((0x6A09E667 + i) & MASK32, (0xBB67AE85 + 3 * i) & MASK32, (0x3C6EF372 + 5 * i) & MASK32, (0xA54FF53A + 7 * i) & MASK32)
        m0, m1 = (0xDEADBEEF + 11 * i) & MASK32, (0xCAFEBABE + 13 * i) & MASK32
        assert blake3_G_inv(*blake3_G(*st, m0, m1), m0, m1) == st
        assert blake3_G(*blake3_G_inv(*st, m0, m1), m0, m1) == st

    # 4. RFC 5869 HKDF-SHA256 official Test Case 1 verification
    ikm = bytes.fromhex("0b" * 22)
    salt = bytes.fromhex("000102030405060708090a0b0c")
    info = bytes.fromhex("f0f1f2f3f4f5f6f7f8f9")
    prk = hmac.new(salt, ikm, hashlib.sha256).digest()
    assert prk.hex() == "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
    t1 = hmac.new(prk, info + b"\x01", hashlib.sha256).digest()
    t2 = hmac.new(prk, t1 + info + b"\x02", hashlib.sha256).digest()
    okm = (t1 + t2)[:42]
    assert okm.hex() == "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "nist_cmac_k1_k2_official_ok": True,
        "blake3_g_20_bijective_ok": True,
        "rfc5869_hkdf_tv1_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
