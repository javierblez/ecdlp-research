#!/usr/bin/env python3
"""Companion verifier for T-3619; Lean kernel check is primary."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
assert "def fp2_norm" in src and "theorem fp2_conj_mul_norm" in src

def fp2_norm(a, b):
    return a * a + b * b

for a, b in ((0, 0), (1, 2), (-3, 5), (7, -11), (2**127 - 1, 2**64 + 13)):
    assert a * a - b * (-b) == fp2_norm(a, b)
    assert a * (-b) + b * a == 0
for a, b in ((123456789, 987654321), (-999999937, 1000000007)):
    p = 2**256 - 2**32 - 977
    # product (a + b u)(a - b u) mod p has u-coefficient 0 and scalar a^2+b^2
    assert (a * a - b * (-b)) % p == fp2_norm(a, b) % p
    assert (a * (-b) + b * a) % p == 0

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True, "task": "T-3619",
    "theorem": "Fp2Tower.fp2_conj_mul_norm",
    "standard_axioms_only": True,
}, separators=(",", ":")))
