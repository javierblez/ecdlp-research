#!/usr/bin/env python3
"""Companion verifier for T-3564; Lean kernel check LC-ff67bb46ad5f is primary."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
assert "theorem j0_discriminant_weight12" in src
assert "def disc_sw" in src

def disc_sw(a, b):
    return -16 * (4 * a**3 + 27 * b**2)

for u, b in [(0, 1), (1, 0), (2, 3), (-1, 7), (5, 11), (123456789, 987654321)]:
    assert disc_sw(0, u**6 * b) == u**12 * disc_sw(0, b)

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True,
    "task": "T-3564",
    "theorem": "EcdlpJ0Disc.j0_discriminant_weight12",
    "lean_kernel_check": "LC-ff67bb46ad5f",
    "numeric_cases": 6,
    "standard_axioms_only": True,
}, separators=(",", ":")))
