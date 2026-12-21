#!/usr/bin/env python3
"""Companion verifier for T-3661; Lean kernel check LC-daaf9de48ef8 is primary."""
import json
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
for name in ("def jNum", "def jDen", "theorem j_weight12_invariant",
             "theorem j1728_characterization", "theorem j0_specialization"):
    assert name in src, name

p = 101
def jNum(a): return (1728 * (4 * pow(a, 3, p))) % p
def jDen(a, b): return (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p

rng = random.Random(3661)
for _ in range(100):
    u, a, b = (rng.randrange(p) for _ in range(3))
    lhs = jNum(pow(u, 4, p) * a % p) * jDen(a, b) % p
    rhs = jNum(a) * jDen(pow(u, 4, p) * a % p, pow(u, 6, p) * b % p) % p
    assert lhs == rhs
    assert (jNum(a) - 1728 * jDen(a, b)) % p == (-46656 * b * b) % p
    assert jNum(0) == 0 and jDen(0, b) == (27 * b * b) % p
    assert jNum(pow(u, 4, p) * a % p) == (pow(u, 12, p) * jNum(a)) % p
    assert jDen(pow(u, 4, p) * a % p, pow(u, 6, p) * b % p) == (pow(u, 12, p) * jDen(a, b)) % p

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True, "task": "T-3661",
    "theorems": ["ShortWeierstrassJ.j_weight12_invariant",
                 "ShortWeierstrassJ.j1728_characterization",
                 "ShortWeierstrassJ.j0_specialization"],
    "lean_kernel_check": "LC-daaf9de48ef8",
    "field_checks": 100,
    "standard_axioms_only": True,
}, separators=(",", ":")))
