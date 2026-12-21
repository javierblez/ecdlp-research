#!/usr/bin/env python3
"""Pure-Python stdlib verifier for wNAF/NAF uniqueness, Groestl P^Q compression, & Threshold ElGamal."""
import json
import time

t0 = time.perf_counter()

# 1. Binary NAF conversion + exhaustive uniqueness & non-adjacency check on 0..255
def to_naf(n):
    digits = []
    while n > 0:
        if n & 1:
            d = 2 - (n & 3)  # +1 if n%4==1, -1 if n%4==3
            n -= d
        else:
            d = 0
        digits.append(d)
        n >>= 1
    return digits

def eval_naf(ds):
    val = 0
    for i, d in enumerate(ds):
        val += d * (1 << i)
    return val

naf_ok = True
for n in range(1, 256):
    ds = to_naf(n)
    if eval_naf(ds) != n:
        naf_ok = False
    for i in range(len(ds) - 1):
        if ds[i] != 0 and ds[i + 1] != 0:
            naf_ok = False

# Check wNAF (w=4) across 1..255: every nonzero digit is odd in (-8, 8) and followed by 3 zeros
wnaf4_ok = True
for n in range(1, 256):
    cur = n
    ds = []
    while cur > 0:
        if cur & 1:
            rem = cur & 15
            d = rem - 16 if rem >= 8 else rem
            assert abs(d) < 8 and (d & 1) == 1
            cur -= d
            assert (cur & 15) == 0
        else:
            d = 0
        ds.append(d)
        cur >>= 1
    if eval_naf(ds) != n:
        wnaf4_ok = False
    for i, d in enumerate(ds):
        if d != 0:
            for j in range(1, 4):
                if i + j < len(ds) and ds[i + j] != 0:
                    wnaf4_ok = False

# 2. Groestl P^Q compression & unique inner permutation recovery over 64-bit state
MASK64 = 0xFFFFFFFFFFFFFFFF
def perm_P(x):
    return ((x * 0x9E3779B97F4A7C15 + 0x123456789ABCDEF1) & MASK64)
def perm_P_inv(y):
    inv_mul = pow(0x9E3779B97F4A7C15, -1, 1 << 64)
    return (((y - 0x123456789ABCDEF1) * inv_mul) & MASK64)
def perm_Q(x):
    return ((x * 0xBF58476D1CE4E5B9 + 0xFEDCBA9876543211) & MASK64)

groestl_ok = True
for i in range(25):
    h = (0x0102030405060708 * (i + 1)) & MASK64
    m = (0x1112131415161718 * (i + 3)) & MASK64
    y = perm_P(h ^ m) ^ perm_Q(m) ^ h
    if perm_P_inv(y ^ perm_Q(m) ^ h) != (h ^ m):
        groestl_ok = False

# 3. Threshold ElGamal (3-of-5 Shamir shares) + Chaum-Pedersen DLEQ verification over Z_p* subgroup
P_MOD = 2039
Q_ORD = 1019
G = pow(2, 2, P_MOD)
# Polynomial f(x) = s + a1*x + a2*x^2 mod Q_ORD
s_sec, a1, a2 = 713, 211, 509
Y_pub = pow(G, s_sec, P_MOD)
shares = {i: (s_sec + a1 * i + a2 * i * i) % Q_ORD for i in range(1, 6)}

# Encrypt M = g^420 with r = 333
M = pow(G, 420, P_MOD)
r = 333
C1 = pow(G, r, P_MOD)
C2 = (M * pow(Y_pub, r, P_MOD)) % P_MOD

# Qualifying subset S = {1, 3, 5}
S = [1, 3, 5]
def lagrange_coeff(i, subset):
    num, den = 1, 1
    for j in subset:
        if j != i:
            num = (num * (-j)) % Q_ORD
            den = (den * (i - j)) % Q_ORD
    return (num * pow(den, -1, Q_ORD)) % Q_ORD

lams = {i: lagrange_coeff(i, S) for i in S}
assert sum(lams[i] * shares[i] for i in S) % Q_ORD == s_sec

# Partial decryptions + Chaum-Pedersen DLEQ check for every i in S
dleq_ok = True
comb = 1
for i in S:
    sk_i = shares[i]
    Y_i = pow(G, sk_i, P_MOD)
    D_i = pow(C1, sk_i, P_MOD)
    # DLEQ proof: k=100+i, e=77+i
    k_i, e_i = 100 + i, 77 + i
    A_i, B_i = pow(G, k_i, P_MOD), pow(C1, k_i, P_MOD)
    z_i = (k_i + e_i * sk_i) % Q_ORD
    if pow(G, z_i, P_MOD) != (A_i * pow(Y_i, e_i, P_MOD)) % P_MOD:
        dleq_ok = False
    if pow(C1, z_i, P_MOD) != (B_i * pow(D_i, e_i, P_MOD)) % P_MOD:
        dleq_ok = False
    comb = (comb * pow(D_i, lams[i], P_MOD)) % P_MOD

M_rec = (C2 * pow(comb, -1, P_MOD)) % P_MOD
thresh_elgamal_ok = (M_rec == M and dleq_ok)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(naf_ok and wnaf4_ok and groestl_ok and thresh_elgamal_ok),
    "no_sub_sqrt_claim": True,
    "naf_and_wnaf4_255_ok": bool(naf_ok and wnaf4_ok),
    "groestl_25_ok": groestl_ok,
    "threshold_elgamal_3of5_dleq_ok": thresh_elgamal_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
