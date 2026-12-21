#!/usr/bin/env python3
"""Companion verifier for T-3653; Lean kernel check LC-1a5e1d9a361c is primary."""
import json
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
for name in ("theorem pohlig_hellman_subgroup_projection", "theorem pohlig_hellman_bezout_crt"):
    assert name in src, name

# Concrete additive group G = Z/35Z, m=5, n=7, u=3, v=-2 (u*m+v*n=1).
N, m, n, u, v = 35, 5, 7, 3, -2
assert u * m + v * n == 1
rng = random.Random(3653)
checks = 0
for _ in range(50):
    x = rng.randrange(0, 400)
    P = rng.randrange(0, N)
    Q = (x * P) % N
    assert (m * n) * P % N == 0
    r1 = x % m
    assert (x - r1) % m == 0
    lhs = (n * Q) % N
    rhs = (r1 * (n * P)) % N
    assert lhs == rhs
    r2 = x % n
    x_crt = r1 * (v * n) + r2 * (u * m)
    assert (x_crt - x) % (m * n) == 0
    assert (x_crt * P) % N == Q
    checks += 1

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True, "task": "T-3653",
    "theorems": ["PohligHellman.pohlig_hellman_subgroup_projection",
                 "PohligHellman.pohlig_hellman_bezout_crt"],
    "lean_kernel_check": "LC-1a5e1d9a361c",
    "group_checks": checks,
    "standard_axioms_only": True,
}, separators=(",", ":")))
