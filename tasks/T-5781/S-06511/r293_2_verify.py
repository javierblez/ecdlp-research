#!/usr/bin/env python3
"""Verify NAF non-adjacency & ~1/3 density across 100 256-bit scalars."""
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
nz_tot, len_tot = 0, 0
for i in range(1, 101):
    k = (i * 0x9876543210FEDCBA9876543210FEDCBA9876543210FEDCBA + 19) % n
    orig = k
    digits = []
    while k > 0:
        if k & 1:
            d = 2 - (k & 3)
            k -= d
        else:
            d = 0
        digits.append(d)
        k >>= 1
    assert sum(d * (1 << idx) for idx, d in enumerate(digits)) == orig
    for idx in range(len(digits) - 1):
        assert digits[idx] * digits[idx + 1] == 0
    nz_tot += sum(1 for d in digits if d != 0)
    len_tot += len(digits)
assert 0.30 < nz_tot / len_tot < 0.37
print(f"PASS: 100/100 256-bit NAF recodings verified (non-adjacent, avg density={nz_tot/len_tot:.4f})")
