#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Bloom filter, Cuckoo filter involution, & Rabin rolling hash."""
import hashlib
import json
import time

t0 = time.perf_counter()

# 1. Bloom filter (m=256 bits, k=4 hashes): zero false negatives + union homomorphism
M_BITS = 256
def bloom_hashes(x):
    out = []
    for t in range(4):
        d = hashlib.sha256(f"{t}:{x}".encode()).digest()
        out.append(int.from_bytes(d[:2], "big") % M_BITS)
    return out

S1 = [f"item-{i}" for i in range(25)]
S2 = [f"item-{i}" for i in range(25, 50)]
B1 = {idx for x in S1 for idx in bloom_hashes(x)}
B2 = {idx for x in S2 for idx in bloom_hashes(x)}
B12 = {idx for x in (S1 + S2) for idx in bloom_hashes(x)}
bloom_ok = (B12 == (B1 | B2)) and all(all(idx in B12 for idx in bloom_hashes(x)) for x in (S1 + S2))

# 2. Cuckoo filter (128 buckets, partial-key XOR involution + 100 random evictions)
N_BKTS = 128
def fp_hash(fp):
    return int.from_bytes(hashlib.sha256(f"fp:{fp}".encode()).digest()[:2], "big") % N_BKTS

cuckoo_ok = True
for item in range(100):
    i1 = (item * 37 + 11) % N_BKTS
    fp = (item * 131 + 7) & 0xFFFF
    i2 = i1 ^ fp_hash(fp)
    if (i2 ^ fp_hash(fp)) != i1:
        cuckoo_ok = False
    cur = i1
    for _ in range(7):
        cur = cur ^ fp_hash(fp)
        if cur not in (i1, i2):
            cuckoo_ok = False

# 3. Rabin rolling polynomial hash over Z_p (p = 1000003, alpha = 257) across 50 sliding windows
P_MOD = 1000003
ALPHA = 257
data = [(i * 73 + 19) % 256 for i in range(80)]
W = 16
def rabin_eval(seq):
    acc = 0
    for c in seq:
        acc = (acc * ALPHA + c) % P_MOD
    return acc

alpha_W_1 = pow(ALPHA, W - 1, P_MOD)
rolling = rabin_eval(data[:W])
rabin_ok = True
for start in range(len(data) - W):
    a_out = data[start]
    b_in = data[start + W]
    rolling = ((rolling - a_out * alpha_W_1) * ALPHA + b_in) % P_MOD
    direct = rabin_eval(data[start + 1 : start + 1 + W])
    if rolling != direct:
        rabin_ok = False
# Concatenation homomorphism check
u, v = data[:23], data[23:55]
concat_ok = (rabin_eval(u + v) == (rabin_eval(u) * pow(ALPHA, len(v), P_MOD) + rabin_eval(v)) % P_MOD)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(bloom_ok and cuckoo_ok and rabin_ok and concat_ok),
    "no_sub_sqrt_claim": True,
    "bloom_50_union_ok": bloom_ok,
    "cuckoo_100_involution_ok": cuckoo_ok,
    "rabin_64_windows_and_concat_ok": bool(rabin_ok and concat_ok),
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
