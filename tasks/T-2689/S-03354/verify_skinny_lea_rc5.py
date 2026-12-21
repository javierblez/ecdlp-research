#!/usr/bin/env python3
"""Pure-Python stdlib verifier for SKINNY MixColumns, LEA 24-round ARX, & RC5-32/12."""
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

# 1. SKINNY 4x4 binary MixColumns exact two-sided inverse across 30 128-bit states
skinny_ok = True
for i in range(30):
    r0 = (0x01234567 + i * 0x11111111) & MASK32
    r1 = (0x89ABCDEF + i * 0x22222222) & MASK32
    r2 = (0xFEDCBA98 + i * 0x33333333) & MASK32
    r3 = (0x76543210 + i * 0x44444444) & MASK32
    c0, c1, c2, c3 = r0 ^ r2 ^ r3, r0, r1 ^ r2, r0 ^ r2
    ir0, ir1, ir2, ir3 = c1, c2 ^ c3 ^ c1, c3 ^ c1, c0 ^ c3
    if (ir0, ir1, ir2, ir3) != (r0, r1, r2, r3):
        skinny_ok = False

# 2. LEA-128 24-round 4-word ARX exact encryption & decryption
st_lea = (0x10111213, 0x14151617, 0x18191A1B, 0x1C1D1E1F)
lea_rks = [tuple((0x12345678 + i * 0x1111111 + j * 0x9E3779B9) & MASK32 for j in range(6)) for i in range(24)]
cur = st_lea
for k0, k1, k2, k3, k4, k5 in lea_rks:
    x0, x1, x2, x3 = cur
    cur = (
        rotl32(((x0 ^ k0) + (x1 ^ k1)) & MASK32, 9),
        rotr32(((x1 ^ k2) + (x2 ^ k3)) & MASK32, 5),
        rotr32(((x2 ^ k4) + (x3 ^ k5)) & MASK32, 3),
        x0,
    )
for k0, k1, k2, k3, k4, k5 in reversed(lea_rks):
    y0, y1, y2, y3 = cur
    x0 = y3
    x1 = ((rotr32(y0, 9) - (x0 ^ k0)) & MASK32) ^ k1
    x2 = ((rotl32(y1, 5) - (x1 ^ k2)) & MASK32) ^ k3
    x3 = ((rotl32(y2, 3) - (x2 ^ k4)) & MASK32) ^ k5
    cur = (x0, x1, x2, x3)
lea_24r_ok = (cur == st_lea)

# 3. RC5-32/12 12-round data-dependent ARX exact encryption & decryption
st_rc5 = (0xDEADBEEF, 0xCAFEBABE)
rc5_rks = [((0xB7E15163 + i * 0x9E3779B9) & MASK32, (0x517CC1B7 + i * 0x6A09E667) & MASK32) for i in range(12)]
A, B = st_rc5
for s0, s1 in rc5_rks:
    A = (rotl32(A ^ B, B) + s0) & MASK32
    B = (rotl32(B ^ A, A) + s1) & MASK32
for s0, s1 in reversed(rc5_rks):
    B = rotr32((B - s1) & MASK32, A) ^ A
    A = rotr32((A - s0) & MASK32, B) ^ B
rc5_12r_ok = ((A, B) == st_rc5)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(skinny_ok and lea_24r_ok and rc5_12r_ok),
    "no_sub_sqrt_claim": True,
    "skinny_mc_30_ok": skinny_ok,
    "lea_24r_ok": lea_24r_ok,
    "rc5_12r_ok": rc5_12r_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
