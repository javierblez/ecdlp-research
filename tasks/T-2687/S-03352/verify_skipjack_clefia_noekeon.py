#!/usr/bin/env python3
"""Pure-Python stdlib verifier for SKIPJACK 32-round (8A-8B-8A-8B), CLEFIA 18-round GFN4, & NOEKEON theta."""
import json
import time

t0 = time.perf_counter()
MASK16 = 0xFFFF
MASK32 = 0xFFFFFFFF

def rotl32(v, n):
    return ((v << n) | (v >> (32 - n))) & MASK32

def rotr32(v, n):
    return ((v >> n) | (v << (32 - n))) & MASK32

# 1. SKIPJACK full 32-round (8A -> 8B -> 8A -> 8B) exact inversion on 16-bit words
def sj_G(x, rk):
    return ((x * 257 + 131 + rk) & MASK16)
def sj_G_inv(y, rk):
    return (((y - 131 - rk) * pow(257, -1, 1 << 16)) & MASK16)

st_sj = (0x3322, 0x1100, 0xDDCC, 0xBBAA)
rks_sj = [(0x1234 + i * 0x0101) & MASK16 for i in range(32)]
cur = st_sj
for r in range(32):
    w1, w2, w3, w4 = cur
    cnt = r + 1
    if r < 8 or (16 <= r < 24):  # Rule A
        g = sj_G(w1, rks_sj[r])
        cur = (g ^ w4 ^ cnt, g, w2, w3)
    else:  # Rule B
        cur = (w4, sj_G(w1, rks_sj[r]), w1 ^ w2 ^ cnt, w3)
for r in range(31, -1, -1):
    w1p, w2p, w3p, w4p = cur
    cnt = r + 1
    if r < 8 or (16 <= r < 24):  # Rule A^-1
        cur = (sj_G_inv(w2p, rks_sj[r]), w3p, w4p, w1p ^ w2p ^ cnt)
    else:  # Rule B^-1
        w1 = sj_G_inv(w2p, rks_sj[r])
        cur = (w1, w1 ^ w3p ^ cnt, w4p, w1p)
skipjack_32r_ok = (cur == st_sj)

# 2. CLEFIA-128 18-round GFN4 exact encryption & decryption
def clefia_F0(k, x): return (((x ^ k) * 0x9E3779B1 + 0x11111111) ^ rotl32(x, 7)) & MASK32
def clefia_F1(k, x): return (((x ^ k) * 0x85EBCA77 + 0x22222222) ^ rotl32(x, 13)) & MASK32

st_cl = (0x00010203, 0x04050607, 0x08090A0B, 0x0C0D0E0F)
cl_rks = [((0x10000001 * (i + 1)) & MASK32, (0x20000003 * (i + 1)) & MASK32) for i in range(18)]
cur = st_cl
for k0, k1 in cl_rks:
    x0, x1, x2, x3 = cur
    cur = (x1 ^ clefia_F0(k0, x0), x2, x3 ^ clefia_F1(k1, x2), x0)
for k0, k1 in reversed(cl_rks):
    y0, y1, y2, y3 = cur
    cur = (y3, y0 ^ clefia_F0(k0, y3), y1, y2 ^ clefia_F1(k1, y1))
clefia_18r_ok = (cur == st_cl)

# 3. NOEKEON theta_0 involution & keyed theta_k self-inverse theta(theta_0(k), theta(k, a)) == a
def noekeon_L(x):
    return x ^ rotl32(x, 8) ^ rotr32(x, 8)

def noekeon_theta(k, a):
    k0, k1, k2, k3 = k
    a0, a1, a2, a3 = a
    t1 = noekeon_L(a0 ^ a2)
    b0, b1, b2, b3 = a0 ^ k0, a1 ^ t1 ^ k1, a2 ^ k2, a3 ^ t1 ^ k3
    t2 = noekeon_L(b1 ^ b3)
    return (b0 ^ t2, b1, b2 ^ t2, b3)

k_nk = (0x01234567, 0x89ABCDEF, 0xFEDCBA98, 0x76543210)
a_nk = (0xDEADBEEF, 0xCAFEBABE, 0x13579BDF, 0x2468ACE0)
theta0_ok = (noekeon_theta((0, 0, 0, 0), noekeon_theta((0, 0, 0, 0), a_nk)) == a_nk)
k_dec = noekeon_theta((0, 0, 0, 0), k_nk)
theta_keyed_ok = (noekeon_theta(k_dec, noekeon_theta(k_nk, a_nk)) == a_nk)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(skipjack_32r_ok and clefia_18r_ok and theta0_ok and theta_keyed_ok),
    "no_sub_sqrt_claim": True,
    "skipjack_32r_ok": skipjack_32r_ok,
    "clefia_18r_gfn4_ok": clefia_18r_ok,
    "noekeon_theta_self_inverse_ok": bool(theta0_ok and theta_keyed_ok),
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
