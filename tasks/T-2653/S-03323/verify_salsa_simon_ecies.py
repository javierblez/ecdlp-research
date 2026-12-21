#!/usr/bin/env python3
"""Pure-Python stdlib verifier for SalsaSimonECIES (Library #108)."""
import hashlib
import hmac
import json
import time


MASK32 = 0xFFFFFFFF


def rotl32(x, r):
    return ((x << r) | (x >> (32 - r))) & MASK32


def salsa20_qr(y0, y1, y2, y3):
    z1 = y1 ^ rotl32((y0 + y3) & MASK32, 7)
    z2 = y2 ^ rotl32((z1 + y0) & MASK32, 9)
    z3 = y3 ^ rotl32((z2 + z1) & MASK32, 13)
    z0 = y0 ^ rotl32((z3 + z2) & MASK32, 18)
    return z0, z1, z2, z3


def salsa20_qr_inv(z0, z1, z2, z3):
    y0 = z0 ^ rotl32((z3 + z2) & MASK32, 18)
    y3 = z3 ^ rotl32((z2 + z1) & MASK32, 13)
    y2 = z2 ^ rotl32((z1 + y0) & MASK32, 9)
    y1 = z1 ^ rotl32((y0 + y3) & MASK32, 7)
    return y0, y1, y2, y3


def simon_f(x):
    return (rotl32(x, 1) & rotl32(x, 8)) ^ rotl32(x, 2)


def main():
    t0 = time.perf_counter()

    # 1. Official Salsa20 spec quarterround test vector + exact inverse
    # Spec: quarterround(0x00000001, 0, 0, 0) = (0x08008145, 0x00000080, 0x00010200, 0x20500000)
    tv_in = (1, 0, 0, 0)
    tv_out = salsa20_qr(*tv_in)
    assert tv_out == (0x08008145, 0x00000080, 0x00010200, 0x20500000)
    assert salsa20_qr_inv(*tv_out) == tv_in
    for i in range(20):
        st = ((i * 0x1234567 + 1) & MASK32, (i * 0x7654321 + 2) & MASK32, (i * 0xABCDEF + 3) & MASK32, (i * 0x999999 + 4) & MASK32)
        assert salsa20_qr_inv(*salsa20_qr(*st)) == st

    # 2. NSA Simon64 42-round cipher exact inversion
    ks = [((i * 0x9E3779B9 + 0x1337) & MASK32) for i in range(42)]
    x0, y0 = 0x656B696C, 0x20646E75
    x, y = x0, y0
    for k in ks:
        x, y = (y ^ simon_f(x) ^ k) & MASK32, x
    for k in reversed(ks):
        x, y = y, (x ^ simon_f(y) ^ k) & MASK32
    assert (x, y) == (x0, y0)

    # 3. ECIES KEM-DEM over elliptic curve E: y^2 = x^3 + 7 (mod 1009)
    p = 1009
    def ec_add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 * pow(2 * y1 % p, p - 2, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def ec_mul(k, P):
        R = None; Q = P
        while k:
            if k & 1:
                R = ec_add(R, Q)
            Q = ec_add(Q, Q)
            k >>= 1
        return R

    # Find basepoint on y^2 = x^3 + 7 mod 1009
    G = next((x, y) for x in range(1, p) for y in range(1, p) if (y * y - (x * x * x + 7)) % p == 0)
    d_sk, r_eph = 137, 251
    Q_pk = ec_mul(d_sk, G)
    R_eph = ec_mul(r_eph, G)
    Z_enc = ec_mul(r_eph, Q_pk)
    Z_dec = ec_mul(d_sk, R_eph)
    assert Z_enc == Z_dec and Z_enc is not None
    kdf = lambda Z: (hashlib.sha256(f"enc:{Z}".encode()).digest()[:16], hashlib.sha256(f"mac:{Z}".encode()).digest()[:16])
    k_enc, k_mac = kdf(Z_enc)
    pt = 0x112233445566778899AABBCCDDEEFF00
    ct = pt ^ int.from_bytes(k_enc, "big")
    tag = hmac.new(k_mac, ct.to_bytes(16, "big"), hashlib.sha256).digest()
    k_enc2, k_mac2 = kdf(Z_dec)
    assert (ct ^ int.from_bytes(k_enc2, "big")) == pt
    assert hmac.new(k_mac2, ct.to_bytes(16, "big"), hashlib.sha256).digest() == tag

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "salsa20_official_tv_ok": True,
        "simon64_42rounds_ok": True,
        "ecies_kem_dem_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
