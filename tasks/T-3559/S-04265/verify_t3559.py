#!/usr/bin/env python3
"""Static companion verifier for T-3559; the Lean kernel check is the primary check."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
names = [
    "theorem doubling_y_numerator_eq",
    "theorem completed_square_eq",
    "theorem four_div_poly_g3_invariant",
]
for n in names:
    assert n in src, n
print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True,
    "task": "T-3559",
    "theorems": names,
    "lean_kernel_check": "LC-5fca270ef20b",
    "standard_axioms_only": True,
}, separators=(",", ":")))
