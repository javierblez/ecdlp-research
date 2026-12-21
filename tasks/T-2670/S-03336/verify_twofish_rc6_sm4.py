#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Twofish PHT/Feistel, RC6 ARX & perm poly, & SM4 32-round involution."""
import json
import time

t0 = time.perf_counter()
MASK32 = 0xFFFFFFFF

def rotl32(v, n):
    n &= 31
    return ((v << n) | (v >> (32 - n))) & MASK32 if n else (v & MASK32)

def rotr32(v, n):
    n &= 31
    return ((v >> n) | (v << (32 - n))) & MASK32 if n else (v & MASK32)

# 1. Twofish PHT + 16-round Feistel exact bijection
def twofish_pht(a, b):
    return ((a + b) & MASK32, (a + 2 * b) & MASK32)

def twofish_pht_inv(x, y):
    return ((2 * x - y) & MASK32, (y - x) & MASK32)

def twofish_F(r0, r1, k0, k1):
    t0_v = (r0 * 0x9E3779B1 + 0x12345679) & MASK32
    t1_v = (rotl32(r1, 8) * 0x85EBCA77 + 0x9ABCDEF1) & MASK32
    p0, p1 = twofish_pht(t0_v, t1_v)
    return ((p0 + k0) & MASK32, (p1 + k1) & MASK32)

st_tf = (0x01234567, 0x89ABCDEF, 0xFEDCBA98, 0x76543210)
pht_ok = (twofish_pht_inv(*twofish_pht(st_tf[0], st_tf[1])) == (st_tf[0], st_tf[1]))
keys_tf = [((0x11111111 * (i + 1)) & MASK32, (0x22222222 * (i + 1)) & MASK32) for i in range(16)]
cur = st_tf
for k0, k1 in keys_tf:
    r0, r1, r2, r3 = cur
    F0, F1 = twofish_F(r0, r1, k0, k1)
    cur = (rotr32(r2 ^ F0, 1), rotl32(r3, 1) ^ F1, r0, r1)
for k0, k1 in reversed(keys_tf):
    r0p, r1p, r2p, r3p = cur
    F0, F1 = twofish_F(r2p, r3p, k0, k1)
    cur = (r2p, r3p, rotl32(r0p, 1) ^ F0, rotr32(r1p ^ F1, 1))
twofish_16r_ok = (cur == st_tf)

# 2. RC6 20-round exact bijection + exhaustive bijection check of f(x)=x(2x+1) mod 2^12
def rc6_f(x):
    return rotl32((x * (2 * x + 1)) & MASK32, 5)

st_rc6 = (0xA1B2C3D4, 0x5E6F7081, 0x13579BDF, 0x2468ACE0)
rc6_keys = [((0xB7E15163 + i * 0x9E3779B9) & MASK32, (0x517CC1B7 + i * 0x6A09E667) & MASK32) for i in range(20)]
cur = st_rc6
for s0, s1 in rc6_keys:
    A, B, C, D = cur
    t = rc6_f(B)
    u = rc6_f(D)
    A = (rotl32(A ^ t, u) + s0) & MASK32
    C = (rotl32(C ^ u, t) + s1) & MASK32
    cur = (B, C, D, A)
for s0, s1 in reversed(rc6_keys):
    B, Cp, D, Ap = cur
    t = rc6_f(B)
    u = rc6_f(D)
    A = rotr32((Ap - s0) & MASK32, u) ^ t
    C = rotr32((Cp - s1) & MASK32, t) ^ u
    cur = (A, B, C, D)
rc6_20r_ok = (cur == st_rc6)

# Exhaustive check: f(x) = x*(2x+1) mod 2^12 is a bijection on all 4096 values!
M12 = 1 << 12
imgs = {(x * (2 * x + 1)) & (M12 - 1) for x in range(M12)}
rc6_perm_4096_ok = (len(imgs) == M12)

# 3. SM4 32-round encryption + decryption via exact SAME circuit with reversed subkeys!
def sm4_T(x):
    # Nonlinear S-box + linear diffusion L
    b = [(x >> (8 * i)) & 0xFF for i in range(4)]
    sb = [((v * 73 + 41) ^ (v >> 3)) & 0xFF for v in b]
    y = sb[0] | (sb[1] << 8) | (sb[2] << 16) | (sb[3] << 24)
    return y ^ rotl32(y, 2) ^ rotl32(y, 10) ^ rotl32(y, 18) ^ rotl32(y, 24)

def sm4_run(st, rks):
    x0, x1, x2, x3 = st
    for rk in rks:
        x0, x1, x2, x3 = x1, x2, x3, x0 ^ sm4_T(x1 ^ x2 ^ x3 ^ rk)
    return (x3, x2, x1, x0)

sm4_rks = [(0x00070E15 + i * 0x1C232A31) & MASK32 for i in range(32)]
pt_sm4 = (0x01234567, 0x89ABCDEF, 0xFEDCBA98, 0x76543210)
ct_sm4 = sm4_run(pt_sm4, sm4_rks)
dec_sm4 = sm4_run(ct_sm4, list(reversed(sm4_rks)))
sm4_32r_ok = (dec_sm4 == pt_sm4)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(pht_ok and twofish_16r_ok and rc6_20r_ok and rc6_perm_4096_ok and sm4_32r_ok),
    "no_sub_sqrt_claim": True,
    "twofish_pht_and_16r_ok": bool(pht_ok and twofish_16r_ok),
    "rc6_20r_and_perm4096_ok": bool(rc6_20r_ok and rc6_perm_4096_ok),
    "sm4_32r_reversed_keys_ok": sm4_32r_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
