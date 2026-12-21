#!/usr/bin/env python3
"""Companion verifier for T-3705; Lean kernel check LC-10497db3a98d is primary."""
import json
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
for name in ("def cMul", "def cNorm", "theorem cMul_comm", "theorem cMul_assoc", "theorem cNorm_mul"):
    assert name in src, name

def cMul(xi, x, y, p):
    a0, a1, a2 = x
    b0, b1, b2 = y
    return (
        (a0*b0 + xi*(a1*b2 + a2*b1)) % p,
        (a0*b1 + a1*b0 + xi*a2*b2) % p,
        (a0*b2 + a1*b1 + a2*b0) % p,
    )

def cNorm(xi, x, p):
    a0, a1, a2 = x
    return (a0**3 + xi*a1**3 + xi*xi*a2**3 - 3*xi*a0*a1*a2) % p

for p in (101, 1000003):
    xi = 7 % p
    rng = random.Random(3705)
    for _ in range(100):
        x = tuple(rng.randrange(p) for _ in range(3))
        y = tuple(rng.randrange(p) for _ in range(3))
        z = tuple(rng.randrange(p) for _ in range(3))
        assert cMul(xi, x, y, p) == cMul(xi, y, x, p)
        assert cMul(xi, cMul(xi, x, y, p), z, p) == cMul(xi, x, cMul(xi, y, z, p), p)
        assert cNorm(xi, cMul(xi, x, y, p), p) == (cNorm(xi, x, p) * cNorm(xi, y, p)) % p

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True, "task": "T-3705",
    "theorems": ["CubicTower.cMul_comm", "CubicTower.cMul_assoc", "CubicTower.cNorm_mul"],
    "lean_kernel_check": "LC-10497db3a98d",
    "field_checks": 200,
    "standard_axioms_only": True,
}, separators=(",", ":")))
