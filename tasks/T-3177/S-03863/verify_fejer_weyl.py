#!/usr/bin/env python3
"""Empirical verifier for FejerWeylCriterion.lean (Fejer Approximation, Weyl Criterion, Kronecker Density)."""

import cmath
import json
import math
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_TEXT = (WORK / "FejerWeylCriterion.lean").read_text(encoding="utf-8")

REQUIRED_THEOREMS = [
    "fejerKernel_eq_trig_sum",
    "intervalIntegral_fejerKernel",
    "fejerKernel_le_on_Icc",
    "fejer_uniform_approx_periodic",
    "tendsto_avg_continuous_periodic_of_weyl",
    "weyl_equidistribution_criterion",
    "weyl_irrational_rotation",
    "kronecker_density_irrational",
]

found = sum(
    1 for name in REQUIRED_THEOREMS
    if re.search(rf"\b(?:theorem|lemma)\s+{re.escape(name)}\b", LEAN_TEXT)
)
no_sorry = not re.search(r"\b(?:sorry|admit)\b", LEAN_TEXT)
no_axiom = not re.search(r"^\s*axiom\s+", LEAN_TEXT, re.MULTILINE)


def e_char(t: float) -> complex:
    return cmath.exp(2j * math.pi * t)


# 1. Exact Fejer kernel identity check across M and t
fejer_max_err = 0.0
for M in [0, 1, 4, 10, 20]:
    for idx in range(1, 13):
        t = idx / 13.7
        s = sum(e_char(k * t) for k in range(M + 1))
        lhs = (abs(s) ** 2) / (M + 1)
        rhs = sum((1.0 - abs(m) / (M + 1)) * e_char(m * t) for m in range(-M, M + 1))
        fejer_max_err = max(fejer_max_err, abs(lhs - rhs))
fejer_identity_ok = fejer_max_err < 1e-11

# 2. Fejer tail bound on [delta, 1 - delta]
tail_ok = True
for M in [5, 25]:
    for delta in [0.1, 0.25]:
        bound = 1.0 / ((M + 1) * math.sin(math.pi * delta) ** 2)
        for j in range(21):
            t = delta + (1.0 - 2.0 * delta) * j / 20.0
            val = (abs(sum(e_char(k * t) for k in range(M + 1))) ** 2) / (M + 1)
            if val > bound + 1e-12:
                tail_ok = False

# 3. Weyl equidistribution & Kronecker density for alpha = sqrt(2) and golden ratio
weyl_ok = True
for alpha in [math.sqrt(2.0), (1.0 + math.sqrt(5.0)) / 2.0]:
    N = 4000
    pts = [(n * alpha) % 1.0 for n in range(N)]
    for a, b in [(0.0, 0.5), (0.2, 0.7), (0.35, 0.95)]:
        freq = sum(1 for u in pts if a <= u < b) / N
        if abs(freq - (b - a)) > 0.02:
            weyl_ok = False
    for h in [1, 2, 3, -2]:
        w = abs(sum(e_char(h * n * alpha) for n in range(N)) / N)
        if w > 0.02:
            weyl_ok = False
    # Kronecker density: hit target y = 0.731 within 0.005 for n >= 100
    hit = any(abs(((n * alpha) % 1.0) - 0.731) < 0.005 for n in range(100, 2000))
    if not hit:
        weyl_ok = False

out = {
    "all_checks_pass": bool(
        found == len(REQUIRED_THEOREMS) and no_sorry and no_axiom and fejer_identity_ok and tail_ok and weyl_ok
    ),
    "lean_theorems_found": found,
    "fejer_identity_ok": fejer_identity_ok,
    "fejer_tail_bound_ok": tail_ok,
    "weyl_kronecker_ok": weyl_ok,
}
print(json.dumps(out))
