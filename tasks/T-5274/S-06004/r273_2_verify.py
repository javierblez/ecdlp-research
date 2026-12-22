#!/usr/bin/env python3
"""Verify Bulletproofs IPA scalar inner-product folding mod secp256k1 order n on 25/25 instances."""
import hashlib
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

for i in range(25):
    a1, a2 = h256(f"sc-a1-{i}"), h256(f"sc-a2-{i}")
    b1, b2 = h256(f"sc-b1-{i}"), h256(f"sc-b2-{i}")
    u = h256(f"sc-u-{i}")
    v = pow(u, -1, n)
    lhs = ((u * a1 + v * a2) * (v * b1 + u * b2)) % n
    rhs = ((a1 * b1 + a2 * b2) + u * u * a1 * b2 + v * v * a2 * b1) % n
    assert lhs == rhs
print("PASS: 25/25 Bulletproofs IPA scalar inner-product foldings verified mod secp256k1 order n")
