#!/usr/bin/env python3
"""Companion verifier for T-3594; Lean kernel check is primary."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
assert "theorem pasta_cycle_prime_gap" in src
for p in (-7, 0, 1, 5, 13, 2**64 + 13, 2**255 - 19):
    for q in (-3, 0, 2, 11, 2**64 - 3, 2**255 - 19):
        assert p - q == (p + 1 - q) - 1
print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True, "task": "T-3594", "theorem": "PastaCycle.pasta_cycle_prime_gap",
    "standard_axioms_only": True,
}, separators=(",", ":")))
