#!/usr/bin/env python3
"""Verify 50/50 Montgomery multiplications MontMul(aR, bR) = (a*b)*R mod N on p_secp and n_secp."""
Rad = 1 << 256
for name, N in [
    ("p_secp", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F),
    ("n_secp", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
]:
    N_prime = (-pow(N, -1, Rad)) % Rad
    def mont_mul(x, y):
        T = x * y
        m = ((T & (Rad - 1)) * N_prime) & (Rad - 1)
        u = (T + m * N) >> 256
        return u - N if u >= N else u
    for i in range(1, 26):
        a = (i * 0x1000003 + 7) % N
        b = (i * 0x2000007 + 19) % N
        aR = (a * Rad) % N
        bR = (b * Rad) % N
        assert mont_mul(aR, bR) == (a * b * Rad) % N
print("PASS: 50/50 Montgomery multiplications verified mod p_secp and n_secp")
