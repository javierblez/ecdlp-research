#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Toom-3 multiplication, NIST P-224 Solinas reduction, & Lopez-Dahab doubling."""
import json
import random
import time

t0 = time.perf_counter()

# 1. Toom-3 (5-point Bodrato-Zanoni) exact big-integer multiplication across 30 random 192-bit pairs
rng = random.Random(1963)
W = 1 << 64
toom3_ok = True
for _ in range(30):
    a0, a1, a2 = rng.randrange(W), rng.randrange(W), rng.randrange(W)
    b0, b1, b2 = rng.randrange(W), rng.randrange(W), rng.randrange(W)
    A = a0 + a1 * W + a2 * W * W
    B = b0 + b1 * W + b2 * W * W
    v0 = a0 * b0
    v1 = (a0 + a1 + a2) * (b0 + b1 + b2)
    vm1 = (a0 - a1 + a2) * (b0 - b1 + b2)
    vm2 = (a0 - 2 * a1 + 4 * a2) * (b0 - 2 * b1 + 4 * b2)
    vinf = a2 * b2
    c0 = v0
    c4 = vinf
    assert (v1 + vm1 - 2 * v0 - 2 * vinf) % 2 == 0
    c2 = (v1 + vm1 - 2 * v0 - 2 * vinf) // 2
    assert (-vm2 - 3 * v0 + v1 + 3 * vm1 + 12 * vinf) % 6 == 0
    c3 = (-vm2 - 3 * v0 + v1 + 3 * vm1 + 12 * vinf) // 6
    assert (vm2 + 3 * v0 + 2 * v1 - 6 * vm1 - 12 * vinf) % 6 == 0
    c1 = (vm2 + 3 * v0 + 2 * v1 - 6 * vm1 - 12 * vinf) // 6
    if c0 + c1 * W + c2 * W**2 + c3 * W**3 + c4 * W**4 != A * B:
        toom3_ok = False

# 2. NIST P-224 Solinas fast 14-limb reduction (p = 2^224 - 2^96 + 1, t = 2^32) across 50 random 448-bit products
P224 = (1 << 224) - (1 << 96) + 1
T32 = 1 << 32
p224_ok = True
for _ in range(50):
    x = rng.randrange(P224)
    y = rng.randrange(P224)
    prod = x * y
    c = [(prod >> (32 * i)) & 0xFFFFFFFF for i in range(14)]
    s1 = sum(c[i] << (32 * i) for i in range(7))
    s2 = (c[7] << 96) + (c[8] << 128) + (c[9] << 160) + (c[10] << 192)
    s3 = (c[11] << 96) + (c[12] << 128) + (c[13] << 160)
    d1 = sum(c[7 + i] << (32 * i) for i in range(7))
    d2 = c[11] + (c[12] << 32) + (c[13] << 64)
    if (s1 + s2 + s3 - d1 - d2) % P224 != prod % P224:
        p224_ok = False

# 3. Lopez-Dahab binary curve doubling over GF(2^4) = GF(2)[u]/(u^4 + u + 1)
def gmul(u, v):
    res = 0
    while v:
        if v & 1:
            res ^= u
        u <<= 1
        if u & 16:
            u ^= 0b10011
        v >>= 1
    return res

def gpow(u, e):
    r = 1
    for _ in range(e):
        r = gmul(r, u)
    return r

a_ld, b_ld = 1, 9
ld_pts = []
for X in range(16):
    for Y in range(16):
        for Z in range(1, 16):
            lhs = gpow(Y, 2) ^ gmul(gmul(X, Y), Z)
            rhs = gmul(gpow(X, 3), Z) ^ gmul(gmul(a_ld, gpow(X, 2)), gpow(Z, 2)) ^ gmul(b_ld, gpow(Z, 4))
            if lhs == rhs:
                ld_pts.append((X, Y, Z))

ld_ok = True
for X1, Y1, Z1 in ld_pts:
    Z3 = gmul(gpow(X1, 2), gpow(Z1, 2))
    X3 = gpow(X1, 4) ^ gmul(b_ld, gpow(Z1, 4))
    Y3 = gmul(gmul(b_ld, gpow(Z1, 4)), Z3) ^ gmul(X3, gmul(a_ld, Z3) ^ gpow(Y1, 2) ^ gmul(b_ld, gpow(Z1, 4)))
    lhs = gpow(Y3, 2) ^ gmul(gmul(X3, Y3), Z3)
    rhs = gmul(gpow(X3, 3), Z3) ^ gmul(gmul(a_ld, gpow(X3, 2)), gpow(Z3, 2)) ^ gmul(b_ld, gpow(Z3, 4))
    if lhs != rhs:
        ld_ok = False

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(toom3_ok and p224_ok and ld_ok),
    "no_sub_sqrt_claim": True,
    "toom3_30_192bit_ok": toom3_ok,
    "solinas_p224_50_ok": p224_ok,
    "lopez_dahab_gf16_pts_ok": len(ld_pts),
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
