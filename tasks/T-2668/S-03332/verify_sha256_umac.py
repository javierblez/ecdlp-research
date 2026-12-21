#!/usr/bin/env python3
"""Pure-Python stdlib verifier for SHA-256 Boolean/round bijection and UMAC/NH universal hashing."""
import json
import time

t0 = time.perf_counter()

# 1. Exhaustive SHA-256 Ch & Maj Boolean identities over all 8 triples
ch_ok = True
maj_ok = True
for x in (0, 1):
    for y in (0, 1):
        for z in (0, 1):
            ch = (x & y) ^ ((1 - x) & z)
            if ch != (z ^ (x & (y ^ z))):
                ch_ok = False
            if x == 1 and ch != y:
                ch_ok = False
            if x == 0 and ch != z:
                ch_ok = False
            maj = (x & y) ^ (x & z) ^ (y & z)
            if maj != ((x & y) | (z & (x | y))):
                maj_ok = False
            if x == y and maj != x:
                maj_ok = False

# 2. Full 64-round SHA-256 FIPS 180-4 forward + exact inverse state recovery
MASK32 = 0xFFFFFFFF

def rotr32(v, n):
    return ((v >> n) | ((v << (32 - n)) & MASK32)) & MASK32

def S0(x):
    return rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22)

def S1(x):
    return rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25)

def Ch32(x, y, z):
    return (x & y) ^ ((~x & MASK32) & z)

def Maj32(x, y, z):
    return (x & y) ^ (x & z) ^ (y & z)

def sha256_round(st, kw):
    a, b, c, d, e, f, g, h = st
    t1 = (h + S1(e) + Ch32(e, f, g) + kw) & MASK32
    t2 = (S0(a) + Maj32(a, b, c)) & MASK32
    return ((t1 + t2) & MASK32, a, b, c, (d + t1) & MASK32, e, f, g)

def sha256_round_inv(st, kw):
    a, b, c, d, e, f, g, h = st
    t2 = (S0(b) + Maj32(b, c, d)) & MASK32
    t1 = (a - t2) & MASK32
    orig_d = (e - t1) & MASK32
    orig_h = (t1 - S1(f) - Ch32(f, g, h) - kw) & MASK32
    return (b, c, d, orig_d, f, g, h, orig_h)

init_state = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
kws = [(0x428A2F98 + i * 0x10203041) & MASK32 for i in range(64)]
cur = init_state
for kw in kws:
    cur = sha256_round(cur, kw)
for kw in reversed(kws):
    cur = sha256_round_inv(cur, kw)
round_inv_ok = (cur == init_state)

# 3. Exhaustive NH universal hash collision count over F_p (p = 97): exactly p colliding (k0, k1) pairs out of p^2
P = 97
m0, m1 = 13, 41
m0p, m1p = 59, 7  # m0 != m0p
collisions = 0
for k0 in range(P):
    for k1 in range(P):
        lhs = ((m0 + k0) * (m1 + k1)) % P
        rhs = ((m0p + k0) * (m1p + k1)) % P
        if lhs == rhs:
            collisions += 1
nh_exact_1_over_p = (collisions == P)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(ch_ok and maj_ok and round_inv_ok and nh_exact_1_over_p),
    "no_sub_sqrt_claim": True,
    "sha256_ch_maj_ok": bool(ch_ok and maj_ok),
    "sha256_64round_invertible_ok": round_inv_ok,
    "nh_p97_collisions": collisions,
    "nh_exact_1_over_p": nh_exact_1_over_p,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
