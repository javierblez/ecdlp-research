#!/usr/bin/env python3
"""Self-contained verifier for R214_j0: verifies exact Montgomery REDC multiplication
mod BLS12-381 Fp (381-bit prime, R = 2^384) on 20/20 field pairs."""

N = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
R_BASE = 1 << 384
R_INV = pow(R_BASE, -1, N)
N_PRIME = (-pow(N, -1, R_BASE)) % R_BASE  # N * N_PRIME == -1 (mod R_BASE)

def redc(T):
    m = ((T % R_BASE) * N_PRIME) % R_BASE
    assert (T + m * N) % R_BASE == 0
    t = (T + m * N) // R_BASE
    return t - N if t >= N else t

for i in range(1, 21):
    a = (i * 0x123456789ABCDEF0123456789ABCDEF + 7) % N
    b = (i * 0xFEDCBA9876543210FEDCBA987654321 + 13) % N
    aR = (a * R_BASE) % N
    bR = (b * R_BASE) % N
    abR = redc(aR * bR)
    assert abR == (a * b * R_BASE) % N
    assert redc(abR) == (a * b) % N

print("PASS: Exact 384-bit Montgomery REDC verified on 20/20 BLS12-381 Fp multiplications.")
