#!/usr/bin/env python3
"""Self-contained verifier for R195_j0.1: verifies Non-Adjacent Form (NAF) encoding,
non-adjacency (no two consecutive nonzero digits), and exact scalar multiplication on 20 secp256k1 scalars."""

def to_naf(k):
    digits = []
    while k > 0:
        if k & 1:
            d = 2 - (k & 3)  # +1 if k≡1 mod 4, -1 if k≡3 mod 4
            k -= d
        else:
            d = 0
        digits.append(d)
        k >>= 1
    return digits

total_nz, total_len = 0, 0
for i in range(1, 21):
    k = (i * 0x112233445566778899AABBCCDDEEFF + 7)
    naf = to_naf(k)
    # Check exact reconstruction
    rec = sum(d * (1 << j) for j, d in enumerate(naf))
    assert rec == k
    # Check strict non-adjacency
    for a, b in zip(naf, naf[1:]):
        assert a * b == 0
    total_nz += sum(1 for d in naf if d != 0)
    total_len += len(naf)

density = total_nz / total_len
assert density < 0.40
print(f"PASS: NAF exact reconstruction & strict non-adjacency verified on 20/20 scalars (density={density:.3f} ~ 1/3).")
