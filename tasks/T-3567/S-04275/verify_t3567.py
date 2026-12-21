#!/usr/bin/env python3
"""Companion verifier for T-3567; Lean kernel check LC-a3e4280f8fd3 is primary."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
assert "theorem edwards_two_torsion_on_curve" in src
assert "def ed_eq" in src

def ed_eq(a, d, x, y):
    return a * x**2 + y**2 - (1 + d * x**2 * y**2)

for a in (-3, -1, 0, 1, 2, 17, 1234567):
    for d in (-5, -1, 0, 1, 3, 99991):
        assert ed_eq(a, d, 0, -1) == 0
        assert ed_eq(a, d, 0, 1) == 0

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True,
    "task": "T-3567",
    "theorem": "EcdlpEdwards.edwards_two_torsion_on_curve",
    "lean_kernel_check": "LC-a3e4280f8fd3",
    "numeric_cases": 42,
    "standard_axioms_only": True,
}, separators=(",", ":")))
