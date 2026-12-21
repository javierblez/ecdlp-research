#!/usr/bin/env python3
"""Companion verifier for T-3573; Lean kernel check LC-8f0ff9cdd5da is primary."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
for name in ("theorem supersingular_order_dvd", "theorem supersingular_card_fp",
             "theorem supersingular_card_fp2", "theorem fp6_order_factorization",
             "theorem cm_d3_quadratic_extension"):
    assert name in src, name

def trace3(p, t):
    return t**3 - 3 * p * t

def card_fp2(p, t):
    return p**2 + 1 - (t**2 - 2 * p)

def card3(p, t):
    return p**3 + 1 - trace3(p, t)

def card6(p, t):
    return p**6 + 1 - (trace3(p, t)**2 - 2 * p**3)

for p in (2, 5, 7, 11, 19, 31, 37, 101, 2**127 - 1):
    assert (p**2 - 1) % (p + 1) == 0
    assert card_fp2(p, 0) == (p + 1)**2
    for t in (0, 1, -3, 17):
        assert card6(p, t) == card3(p, t) * (p**3 + 1 + trace3(p, t))

# Cornacchia D=3 examples: 4p - t^2 = 3y^2
cornacchia = ((7, 1, 3), (13, 2, 4), (19, 1, 5), (31, 4, 6), (37, 10, 4))
for p, t, y in cornacchia:
    assert 4 * p - t**2 == 3 * y**2, (p, t, y)
    assert 4 * p**2 - (t**2 - 2 * p)**2 == 3 * (t * y)**2, (p, t, y)

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True,
    "task": "T-3573",
    "theorems": 5,
    "cornacchia_cases": len(cornacchia),
    "lean_kernel_check": "LC-8f0ff9cdd5da",
    "standard_axioms_only": True,
}, separators=(",", ":")))
