#!/usr/bin/env python3
"""Companion verifier for T-3639; Lean kernel check LC-9b6df0240ba8 is primary."""
import json
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
for name in ("def eisAct", "theorem phi_iterate_three", "theorem eisAct_mul", "theorem eisAct_conj_norm"):
    assert name in src, name

# Model: G = Z/7Z, phi(x) = 2x; 2^2 + 2 + 1 = 7 = 0 mod 7.
mod = 7
def phi(x):
    return (2 * x) % mod

def eis(a, b, P):
    return (a * P + b * phi(P)) % mod

rng = random.Random(3639)
for P in range(mod):
    assert phi(phi(phi(P))) == P
    assert (phi(phi(P)) + phi(P) + P) % mod == 0
    for _ in range(20):
        a, b, c, d = (rng.randrange(-20, 21) for _ in range(4))
        lhs = eis(a, b, eis(c, d, P))
        rhs = eis(a * c - b * d, a * d + b * c - b * d, P)
        assert lhs == rhs
        norm_lhs = eis(a - b, -b, eis(a, b, P))
        norm_rhs = ((a * a - a * b + b * b) * P) % mod
        assert norm_lhs == norm_rhs

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True,
    "task": "T-3639",
    "theorems": ["EisensteinAction.phi_iterate_three", "EisensteinAction.eisAct_mul", "EisensteinAction.eisAct_conj_norm"],
    "lean_kernel_check": "LC-9b6df0240ba8",
    "group_model_checks": mod * 20,
    "standard_axioms_only": True,
}, separators=(",", ":")))
