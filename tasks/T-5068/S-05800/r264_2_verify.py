#!/usr/bin/env python3
"""Verify scalar Schnorr key & nonce extraction from 25 forked transcript pairs mod secp256k1 order n."""
import hashlib
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

for i in range(25):
    d = h256(f"sc-d-{i}")
    k = h256(f"sc-k-{i}")
    e1, e2 = h256(f"sc-e1-{i}"), h256(f"sc-e2-{i}")
    s1 = (k + e1 * d) % n
    s2 = (k + e2 * d) % n
    inv_de = pow(e1 - e2, -1, n)
    d_rec = ((s1 - s2) * inv_de) % n
    k_rec = ((e1 * s2 - e2 * s1) * inv_de) % n
    assert d_rec == d and k_rec == k, f"Scalar extraction failed at i={i}"
print("PASS: 25/25 forked Schnorr scalar key & nonce extractions verified mod secp256k1 order n")
