#!/usr/bin/env python3
"""Pure-Python stdlib verifier for XTEA 64-round, Camellia/MISTY1 FL/FL^-1, & Threefish MIX."""
import json
import time

t0 = time.perf_counter()
MASK32 = 0xFFFFFFFF
MASK64 = 0xFFFFFFFFFFFFFFFF

def rotl(v, n, bits):
    mask = (1 << bits) - 1
    return ((v << n) | (v >> (bits - n))) & mask

def rotr(v, n, bits):
    mask = (1 << bits) - 1
    return ((v >> n) | (v << (bits - n))) & mask

# 1. XTEA 64-round (32 cycles) exact encryption/decryption (Needham-Wheeler 1997)
DELTA = 0x9E3779B9
key_xtea = [0x01234567, 0x89ABCDEF, 0xFEDCBA98, 0x76543210]

def xtea_enc(v0, v1, key, cycles=32):
    s = 0
    for _ in range(cycles):
        v0 = (v0 + ((((v1 << 4) ^ (v1 >> 5)) + v1) ^ ((s + key[s & 3]) & MASK32))) & MASK32
        s = (s + DELTA) & MASK32
        v1 = (v1 + ((((v0 << 4) ^ (v0 >> 5)) + v0) ^ ((s + key[(s >> 11) & 3]) & MASK32))) & MASK32
    return (v0, v1)

def xtea_dec(v0, v1, key, cycles=32):
    s = (DELTA * cycles) & MASK32
    for _ in range(cycles):
        v1 = (v1 - ((((v0 << 4) ^ (v0 >> 5)) + v0) ^ ((s + key[(s >> 11) & 3]) & MASK32))) & MASK32
        s = (s - DELTA) & MASK32
        v0 = (v0 - ((((v1 << 4) ^ (v1 >> 5)) + v1) ^ ((s + key[s & 3]) & MASK32))) & MASK32
    return (v0, v1)

pt_xtea = (0xDEADBEEF, 0xCAFEBABE)
ct_xtea = xtea_enc(*pt_xtea, key_xtea)
xtea_64r_ok = (xtea_dec(*ct_xtea, key_xtea) == pt_xtea)

# 2. Camellia RFC 3713 FL / FL^-1 exact bijection across 20 test vectors
def camellia_fl(xL, xR, kL, kR):
    yR = xR ^ rotl(xL & kL, 1, 32)
    yL = xL ^ (yR | kR)
    return (yL, yR)

def camellia_fl_inv(yL, yR, kL, kR):
    xL = yL ^ (yR | kR)
    xR = yR ^ rotl(xL & kL, 1, 32)
    return (xL, xR)

fl_ok = True
for i in range(20):
    xL = (0x12345678 + i * 0x11111111) & MASK32
    xR = (0x9ABCDEF0 + i * 0x22222222) & MASK32
    kL = (0xA5A5A5A5 ^ (i * 0x01010101)) & MASK32
    kR = (0x5A5A5A5A ^ (i * 0x10101010)) & MASK32
    if camellia_fl_inv(*camellia_fl(xL, xR, kL, kR), kL, kR) != (xL, xR):
        fl_ok = False

# 3. Skein / Threefish-256 72-round MIX + word-permutation + subkey injection exact inversion
ROT_256 = [
    (14, 16), (52, 57), (23, 40), (5, 37),
    (25, 33), (46, 12), (58, 22), (32, 32),
]

def threefish_mix(x0, x1, r):
    y0 = (x0 + x1) & MASK64
    y1 = rotl(x1, r, 64) ^ y0
    return (y0, y1)

def threefish_mix_inv(y0, y1, r):
    x1 = rotr(y1 ^ y0, r, 64)
    x0 = (y0 - x1) & MASK64
    return (x0, x1)

st_tf = [0x0123456789ABCDEF, 0xFEDCBA9876543210, 0x0F1E2D3C4B5A6978, 0x8796A5B4C3D2E1F0]
subkeys = [[(0x1111111111111111 * (s + j + 1)) & MASK64 for j in range(4)] for s in range(19)]
cur = list(st_tf)
for rnd in range(72):
    if rnd % 4 == 0:
        sk = subkeys[rnd // 4]
        cur = [(cur[j] + sk[j]) & MASK64 for j in range(4)]
    r0, r1 = ROT_256[rnd % 8]
    cur[0], cur[1] = threefish_mix(cur[0], cur[1], r0)
    cur[2], cur[3] = threefish_mix(cur[2], cur[3], r1)
    cur = [cur[0], cur[3], cur[2], cur[1]]
cur = [(cur[j] + subkeys[18][j]) & MASK64 for j in range(4)]

# Exact inverse
cur = [(cur[j] - subkeys[18][j]) & MASK64 for j in range(4)]
for rnd in range(71, -1, -1):
    cur = [cur[0], cur[3], cur[2], cur[1]]
    r0, r1 = ROT_256[rnd % 8]
    cur[0], cur[1] = threefish_mix_inv(cur[0], cur[1], r0)
    cur[2], cur[3] = threefish_mix_inv(cur[2], cur[3], r1)
    if rnd % 4 == 0:
        sk = subkeys[rnd // 4]
        cur = [(cur[j] - sk[j]) & MASK64 for j in range(4)]
threefish_72r_ok = (cur == st_tf)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(xtea_64r_ok and fl_ok and threefish_72r_ok),
    "no_sub_sqrt_claim": True,
    "xtea_64r_ok": xtea_64r_ok,
    "camellia_fl_20_ok": fl_ok,
    "threefish256_72r_ok": threefish_72r_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
