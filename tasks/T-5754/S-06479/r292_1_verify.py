#!/usr/bin/env python3
"""Verify 50/50 256-bit Montgomery REDC reductions mod p_secp and n_secp (R = 2^256)."""
Rad = 1 << 256
for name, N in [
    ("p_secp", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F),
    ("n_secp", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
]:
    R_inv = pow(Rad, -1, N)
    N_prime = (-pow(N, -1, Rad)) % Rad
    for i in range(1, 26):
        a = (i * 0x123456789ABCDEF0123456789ABCDEF + 7) % N
        b = (i * 0xFEDCBA9876543210FEDCBA987654321 + 13) % N
        T = a * b
        m = ((T & (Rad - 1)) * N_prime) & (Rad - 1)
        u = (T + m * N) >> 256
        assert u * Rad == T + m * N
        assert (u - T * R_inv) % N == 0
print("PASS: 50/50 256-bit Montgomery REDC reductions verified mod p_secp and n_secp")
