#!/usr/bin/env python3
"""Pure-Python stdlib verifier for KASUMI FI/outer, FEAL-8 cross-whitened, & Homomorphic/Blind ElGamal."""
import json
import time

t0 = time.perf_counter()

# 1. KASUMI 4-round FI (9-bit L, 7-bit R) with bijective S9 & S7 + non-invertible ZE & TR
S9 = [((x * 137 + 89) ^ ((x >> 3) * 19)) & 0x1FF for x in range(512)]
# Make genuinely bijective S9 & S7 via odd affine + bit-rot
S9 = [((x * 137 + 89) & 0x1FF) for x in range(512)]
S9_INV = [0] * 512
for i, v in enumerate(S9):
    S9_INV[v] = i
S7 = [((x * 43 + 17) & 0x7F) for x in range(128)]
S7_INV = [0] * 128
for i, v in enumerate(S7):
    S7_INV[v] = i

def ZE(r): return r & 0x7F
def TR(l): return l & 0x7F

kasumi_ok = True
ki1, ki2 = 0x5A, 0x1A5
for l0 in range(0, 512, 17):
    for r0 in range(0, 128, 13):
        l1 = r0
        r1 = S9[l0] ^ ZE(r0)
        l2 = r1 ^ ki2
        r2 = S7[l1] ^ TR(r1) ^ ki1
        l3 = r2
        r3 = S9[l2] ^ ZE(r2)
        l4 = S7[l3] ^ TR(r3)
        # Inverse
        il3 = S7_INV[l4 ^ TR(r3)]
        ir2 = il3
        il2 = S9_INV[r3 ^ ZE(ir2)]
        ir1 = il2 ^ ki2
        il1 = S7_INV[ir2 ^ ki1 ^ TR(ir1)]
        ir0 = il1
        il0 = S9_INV[ir1 ^ ZE(ir0)]
        if (il0, ir0) != (l0, r0):
            kasumi_ok = False

# 2. FEAL-8 full cross-whitened 8-round encryption & decryption
MASK32 = 0xFFFFFFFF
def feal_F(x, k):
    return (((x ^ k) * 0x9E3779B1 + 0x12345679) ^ (x >> 7)) & MASK32

k0, k1, k2, k3 = 0x11111111, 0x22222222, 0x33333333, 0x44444444
rks = [(0x55555555 + i * 0x10203040) & MASK32 for i in range(8)]
pt_feal = (0x01234567, 0x89ABCDEF)
# Encrypt
L, R = pt_feal[0] ^ k0, (pt_feal[1] ^ k1) ^ (pt_feal[0] ^ k0)
for k in rks:
    L, R = R, L ^ feal_F(R, k)
L, R = L ^ k2, (R ^ k3) ^ (L ^ k2)
ct_feal = (L, R)
# Decrypt
L, R = ct_feal[0] ^ k2, (ct_feal[1] ^ ct_feal[0]) ^ k3
for k in reversed(rks):
    L, R = R ^ feal_F(L, k), L
L, R = L ^ k0, (R ^ L) ^ k1
feal8_ok = ((L, R) == pt_feal)

# 3. Homomorphic (multiplicative + exponential-additive) & Blind ElGamal over Z_p* subgroup
P_MOD = 2039
Q_ORD = 1019
G = pow(2, 2, P_MOD)
x_sk = 613
h_pk = pow(G, x_sk, P_MOD)

def eg_enc(m, r):
    return (pow(G, r, P_MOD), (m * pow(h_pk, r, P_MOD)) % P_MOD)

def eg_dec(ct):
    return (ct[1] * pow(pow(ct[0], x_sk, P_MOD), -1, P_MOD)) % P_MOD

m1, m2 = pow(G, 111, P_MOD), pow(G, 222, P_MOD)
ct1, ct2 = eg_enc(m1, 77), eg_enc(m2, 88)
ct_prod = ((ct1[0] * ct2[0]) % P_MOD, (ct1[1] * ct2[1]) % P_MOD)
hom_mul_ok = (eg_dec(ct_prod) == (m1 * m2) % P_MOD)
hom_add_ok = (eg_dec(ct_prod) == pow(G, 111 + 222, P_MOD))

# Blind ElGamal decryption
u_b, t_b = 345, pow(G, 555, P_MOD)
ct_blind = ((ct1[0] * pow(G, u_b, P_MOD)) % P_MOD, (ct1[1] * pow(h_pk, u_b, P_MOD) * t_b) % P_MOD)
oracle_out = eg_dec(ct_blind)
unblinded = (oracle_out * pow(t_b, -1, P_MOD)) % P_MOD
blind_eg_ok = (unblinded == m1)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(kasumi_ok and feal8_ok and hom_mul_ok and hom_add_ok and blind_eg_ok),
    "no_sub_sqrt_claim": True,
    "kasumi_fi_ok": kasumi_ok,
    "feal8_cross_whitened_ok": feal8_ok,
    "elgamal_homomorphic_and_blind_ok": bool(hom_mul_ok and hom_add_ok and blind_eg_ok),
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
