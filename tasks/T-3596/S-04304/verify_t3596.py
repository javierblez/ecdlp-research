#!/usr/bin/env python3
"""Companion verifier for T-3596; Lean kernel check LC-5d55384533c9 is primary."""
import json
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "Main.lean")).read()
for bad in ("sorry", "axiom", "native_decide", "#check", "#eval", "#print", "macro"):
    assert bad not in src, bad
assert "theorem glv_2d_cauchy_schwarz" in src

# 2D integer Cauchy-Schwarz checks.
for a, b, c, d in ((3, 4, 5, 12), (-7, 2, 11, -5), (0, 0, 1, 2), (10**18, -3, 7, 10**15)):
    assert (a * c + b * d) ** 2 <= (a * a + b * b) * (c * c + d * d)
rng = random.Random(3596)
for _ in range(200):
    a, b, c, d = (rng.randrange(-(1 << 80), 1 << 80) for _ in range(4))
    assert (a * c + b * d) ** 2 <= (a * a + b * b) * (c * c + d * d)

# secp256k1 GLV decomposition bounds on 20 256-bit scalars.
p = 2**256 - 2**32 - 977
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
assert pow(beta, 3, p) == 1 and beta != 1
assert (lam * lam + lam + 1) % n == 0 and pow(lam, 3, n) == 1

def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]

def nearest_div(a, b):
    if a >= 0:
        return (a + b // 2) // b
    return -((-a + b // 2) // b)

def gauss_reduce(b1, b2):
    while True:
        if dot(b2, b2) < dot(b1, b1):
            b1, b2 = b2, b1
        mu = nearest_div(dot(b1, b2), dot(b1, b1))
        if mu == 0:
            return b1, b2
        b2 = (b2[0] - mu * b1[0], b2[1] - mu * b1[1])

b1, b2 = gauss_reduce((n, 0), ((-lam) % n, 1))
det = b1[0] * b2[1] - b1[1] * b2[0]
assert abs(det) == n

def decompose(k):
    n1 = nearest_div(k * b2[1], det)
    n2 = nearest_div(-b1[1] * k, det)
    best = None
    for d1 in range(-2, 3):
        for d2 in range(-2, 3):
            a = n1 + d1
            b = n2 + d2
            u = a * b1[0] + b * b2[0]
            v = a * b1[1] + b * b2[1]
            k1, k2 = k - u, -v
            assert (k1 + k2 * lam - k) % n == 0
            score = max(abs(k1), abs(k2))
            if best is None or score < best[0]:
                best = (score, k1, k2)
    return best[1], best[2]

rng2 = random.Random(3596)
checked = 0
for _ in range(20):
    k = rng2.getrandbits(256) % n
    k1, k2 = decompose(k)
    assert (k1 + k2 * lam - k) % n == 0
    assert abs(k1) < 2**128 and abs(k2) < 2**128, (hex(k), k1, k2)
    checked += 1

print("ECDLP_RESULT_JSON: " + json.dumps({
    "ok": True,
    "task": "T-3596",
    "theorem": "GlvLattice.glv_2d_cauchy_schwarz",
    "lean_kernel_check": "LC-5d55384533c9",
    "glv_scalars_checked": checked,
    "standard_axioms_only": True,
}, separators=(",", ":")))
