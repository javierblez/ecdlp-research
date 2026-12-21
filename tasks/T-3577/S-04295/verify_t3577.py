#!/usr/bin/env python3
"""Companion verifier for T-3577; Lean kernel check LC-c5176db96526 is primary."""
import json
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
assert "theorem mixed_add_preserves_curve" in src

def sqrt_mod_p3mod4(a, p):
    y = pow(a % p, (p + 1) // 4, p)
    return y if (y * y - a) % p == 0 else None

p = 1_000_003
b = 7
rng = random.Random(3577)
checked = 0
for _ in range(200):
    if checked >= 20:
        break
    x2 = rng.randrange(1, p)
    y2 = sqrt_mod_p3mod4(x2**3 + b, p)
    if y2 is None:
        continue
    X1 = rng.randrange(1, p)
    Z1 = rng.randrange(1, p)
    Y1 = sqrt_mod_p3mod4(X1**3 + b * Z1**6, p)
    if Y1 is None:
        continue
    u = x2 * Z1**2 % p
    v = y2 * Z1**3 % p
    H = (u - X1) % p
    Rr = (v - Y1) % p
    X3 = (Rr**2 - H**3 - 2 * X1 * H**2) % p
    Y3 = (Rr * (X1 * H**2 - X3) - Y1 * H**3) % p
    Z3 = Z1 * H % p
    assert (Y1**2 - X1**3 - b * Z1**6) % p == 0
    assert (Y3**2 - X3**3 - b * Z3**6) % p == 0, (x2, y2, X1, Y1, Z1)
    checked += 1
assert checked == 20

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True,
    "task": "T-3577",
    "theorem": "EcdlpJacobianMixed.mixed_add_preserves_curve",
    "lean_kernel_check": "LC-c5176db96526",
    "field_checks": checked,
    "standard_axioms_only": True,
}, separators=(",", ":")))
