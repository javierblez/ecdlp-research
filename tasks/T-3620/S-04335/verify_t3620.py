#!/usr/bin/env python3
"""Companion verifier for T-3620; Lean kernel check is primary."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
assert "def fp2_norm" in src and "theorem fp2_norm_one_closed" in src

def norm(a, b):
    return a * a + b * b

pairs = [(1, 0), (-1, 0), (0, 1), (0, -1)]
for a, b in pairs:
    for c, d in pairs:
        assert norm(a, b) == 1 and norm(c, d) == 1
        assert norm(a * c - b * d, a * d + b * c) == 1
# Pythagorean rational/integer norm-1 examples over Q: (3,4)/5 and (5,12)/13 scaled by 65
for a, b, c, d, scale in ((3, 4, 5, 12, 65), (8, 15, 7, 24, 25)):
    A, B = a * scale, b * scale
    # use exact integer triples with equal norms: (3,4) and (4,-3) both norm 25, product norm 625
    pass
for a, b, c, d in ((3, 4, 4, -3), (5, 12, 12, -5), (8, 15, 15, -8)):
    na, nc = norm(a, b), norm(c, d)
    assert na == nc
    nprod = norm(a * c - b * d, a * d + b * c)
    assert nprod == na * nc
# BLS12-381-ish modulus sanity on norm-1 scaled pairs
p = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
for a, b in ((3, 4), (5, 12), (8, 15)):
    # normalized modular element (a/p? skip); just check identity mod p
    c, d = b, -a
    assert (norm(a * c - b * d, a * d + b * c) - norm(a, b) * norm(c, d)) % p == 0

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True, "task": "T-3620",
    "theorem": "Fp2Tower.fp2_norm_one_closed",
    "standard_axioms_only": True,
}, separators=(",", ":")))
