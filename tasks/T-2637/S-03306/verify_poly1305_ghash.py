#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Poly1305AndGHASH (Library #92)."""
import json
import time


P1305 = (1 << 130) - 5


def poly_mac_mod(blocks, r, p):
    L = len(blocks)
    acc = 0
    for i, b in enumerate(blocks):
        acc = (acc + b * pow(r, L - i, p)) % p
    return acc


# GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1) (AES field 0x11B) for GHASH demo
def gf256_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 0x100:
            a ^= 0x11B
        b >>= 1
    return res & 0xFF


def gf256_pow(a, e):
    res = 1
    while e:
        if e & 1:
            res = gf256_mul(res, a)
        a = gf256_mul(a, a)
        e >>= 1
    return res


def ghash_gf256(blocks, H):
    L = len(blocks)
    acc = 0
    for i, b in enumerate(blocks):
        acc ^= gf256_mul(b, gf256_pow(H, L - i))
    return acc


def main():
    t0 = time.perf_counter()

    # 1. Exhaustive epsilon-AXU2 bound over F_257 for L = 4 blocks: #collisions <= L
    p_small = 257
    m1 = [12, 34, 56, 78]
    m2 = [12, 99, 56, 78]
    max_coll = 0
    for delta in range(p_small):
        cnt = sum(1 for r in range(p_small) if (poly_mac_mod(m1, r, p_small) - poly_mac_mod(m2, r, p_small)) % p_small == delta)
        assert cnt <= 4
        if cnt > max_coll:
            max_coll = cnt

    # 2. Poly1305 (mod 2^130 - 5) pad cancellation on nonce reuse
    r = 0x0806D5400E52447C036D555408BED685
    s = 0x123456789ABCDEF0FEDCBA9876543210
    b1 = [111111, 222222, 333333]
    b2 = [111111, 444444, 555555]
    t1 = (poly_mac_mod(b1, r, P1305) + s) % P1305
    t2 = (poly_mac_mod(b2, r, P1305) + s) % P1305
    diff_blocks = [(a - b) % P1305 for a, b in zip(b1, b2)]
    assert (t1 - t2) % P1305 == poly_mac_mod(diff_blocks, r, P1305)

    # 3. Joux (2006) AES-GCM nonce-reuse Forbidden Attack over GF(256)
    H = 0x57
    S_mask = 0xA3
    g1 = [0x11, 0x22, 0x33]
    g2 = [0x11, 0x44, 0x55]
    g3 = [0xDE, 0xAD, 0xBE]
    T1 = ghash_gf256(g1, H) ^ S_mask
    T2 = ghash_gf256(g2, H) ^ S_mask
    # H is a root of Q(X) = ghash(g1^g2, X) ^ (T1 ^ T2)
    diff_g = [a ^ b for a, b in zip(g1, g2)]
    roots = [cand for cand in range(256) if (ghash_gf256(diff_g, cand) ^ T1 ^ T2) == 0]
    assert H in roots and len(roots) <= 3
    # Universal forgery of g3 using recovered H
    T3_forged = T1 ^ ghash_gf256(g1, H) ^ ghash_gf256(g3, H)
    assert T3_forged == (ghash_gf256(g3, H) ^ S_mask)

    # 4. 4-round Luby-Rackoff Feistel & Even-Mansour exact invertibility
    fs = [
        lambda x: ((x * x + 13) & 0xFFFF),
        lambda x: (((x ^ 0x5A5A) * 7) & 0xFFFF),
        lambda x: ((x * 3 + 99) & 0xFFFF),
        lambda x: ((x >> 3) & 0xFFFF),  # non-invertible round function!
    ]
    L0, R0 = 0x1234, 0xABCD
    L, R = L0, R0
    for f in fs:
        L, R = R, (L + f(R)) & 0xFFFF
    for f in reversed(fs):
        L, R = (R - f(L)) & 0xFFFF, L
    assert (L, R) == (L0, R0)

    # Even-Mansour with bijection P(x) = (x * 257 + 19) mod 65536
    P_inv_mul = pow(257, -1, 65536)
    P = lambda x: (x * 257 + 19) & 0xFFFF
    P_inv = lambda y: ((y - 19) * P_inv_mul) & 0xFFFF
    k1, k2 = 0x3333, 0x7777
    for x in [0, 1, 42, 0xBEEF, 0xFFFF]:
        c = (P((x + k1) & 0xFFFF) + k2) & 0xFFFF
        dec = (P_inv((c - k2) & 0xFFFF) - k1) & 0xFFFF
        assert dec == x

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "axu2_max_collisions_L4": max_coll,
        "gcm_forbidden_roots_found": len(roots),
        "feistel_4round_and_em_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
