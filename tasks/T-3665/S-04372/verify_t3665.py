#!/usr/bin/env python3
"""Companion verifier for T-3665; Lean kernel check LC-4e7ff05714e5 is primary."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
for name in ("def curve_eq", "def psi3_j0", "theorem j0_cube_root_split",
             "theorem j0_cube_root_two_torsion", "theorem j0_rational_three_torsion"):
    assert name in src, name

# Work over F_7 with w=2: w^2+w+1=7=0 mod 7.
p, w = 7, 2
assert (w * w + w + 1) % p == 0
b, c = 6, 1  # c^3 = 1 = -6 mod 7
assert pow(c, 3, p) == (-b) % p
for x in range(p):
    lhs = (x**3 + b) % p
    rhs = ((x - c) * (x - w * c) * (x - w * w * c)) % p
    assert lhs == rhs
for x in (c, w * c, w * w * c):
    assert (pow(x, 3, p) + b) % p == 0
    assert (0 * 0 - (pow(x, 3, p) + b)) % p == 0
# b = y0^2 = 4 mod 7, points (0, +/-2), psi_3 at x=0 is 0.
b2, y0 = 4, 2
assert b2 == y0 * y0 % p
for y in (y0, -y0):
    assert (y * y - (0**3 + b2)) % p == 0
assert (3 * 0**4 + 12 * b2 * 0) % p == 0

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True, "task": "T-3665",
    "theorems": ["J0TorsionObstruction.j0_cube_root_split",
                 "J0TorsionObstruction.j0_cube_root_two_torsion",
                 "J0TorsionObstruction.j0_rational_three_torsion"],
    "lean_kernel_check": "LC-4e7ff05714e5",
    "field_checks": 7,
    "standard_axioms_only": True,
}, separators=(",", ":")))
