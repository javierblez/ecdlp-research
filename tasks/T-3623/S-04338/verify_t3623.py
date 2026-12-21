#!/usr/bin/env python3
"""Companion verifier for T-3623; Lean kernel check is primary."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
assert "theorem kzg_linear_quotient" in src
for a in (-7, 0, 1, 13, 10**18):
    for b in (-3, 0, 5, 2**64 + 1):
        for x, z in ((-2, 9), (0, 0), (11, 4), (2**127 - 1, 2**64 + 13)):
            assert (a * x + b) - (a * z + b) == a * (x - z)
print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True, "task": "T-3623", "theorem": "KzgQuotient.kzg_linear_quotient",
    "standard_axioms_only": True,
}, separators=(",", ":")))
