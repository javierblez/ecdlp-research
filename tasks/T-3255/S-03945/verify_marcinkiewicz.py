#!/usr/bin/env python3
"""Empirical verifier for MarcinkiewiczInterpolation.lean (Marcinkiewicz Real Interpolation 1939 & Layer-Cake)."""

import json
import math
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_TEXT = (WORK / "MarcinkiewiczInterpolation.lean").read_text(encoding="utf-8")

REQUIRED_THEOREMS = [
    "chebyshev_distrib",
    "strong_type_implies_weak_type",
    "lintegral_rpow_Ioo",
    "lintegral_rpow_Ioi",
    "layer_cake_lintegral",
    "lintegral_truncHigh_tail",
    "lintegral_truncLow_tail",
    "marcinkiewicz_weak_inf",
    "marcinkiewicz_weak_one_inf",
    "marcinkiewicz_general_scale",
    "marcinkiewicz_general_optimal",
]

found = sum(
    1 for name in REQUIRED_THEOREMS
    if re.search(rf"\b(?:theorem|lemma)\s+{re.escape(name)}\b", LEAN_TEXT)
)
no_sorry = not re.search(r"\b(?:sorry|admit)\b", LEAN_TEXT)
no_axiom = not re.search(r"^\s*axiom\s+", LEAN_TEXT, re.MULTILINE)

# 1. Numerical verification of Layer-Cake identity on discrete finite measure spaces
vals = [0.0, 0.4, 1.3, 2.7, 3.1, 0.9, 5.2]
weights = [1.0, 0.5, 2.0, 1.5, 0.75, 1.25, 0.25]
layer_cake_ok = True
for p in [1.0, 1.5, 2.0, 3.5]:
    lhs = sum(w * (abs(v) ** p) for v, w in zip(vals, weights))
    # Piecewise exact integral of p * t^(p-1) * mu({|f| > t}) over intervals between sorted distinct |v|
    levels = sorted(set(abs(v) for v in vals))
    rhs = 0.0
    prev = 0.0
    for lvl in levels:
        if lvl > prev:
            mu_above = sum(w for v, w in zip(vals, weights) if abs(v) >= lvl)
            rhs += mu_above * (lvl ** p - prev ** p)
            prev = lvl
    if abs(lhs - rhs) > 1e-10:
        layer_cake_ok = False

# 2. Verify optimal Marcinkiewicz cutoff gamma equalizes weak-(p0,p0) & weak-(p1,p1) terms and satisfies 1/p = theta/p0 + (1-theta)/p1
optimal_const_ok = True
for p0, p, p1, K, C0, C1 in [
    (1.0, 1.5, 3.0, 1.0, 2.0, 1.5),
    (1.0, 2.0, 4.0, 1.25, 3.0, 0.8),
    (1.5, 2.5, 6.0, 2.0, 1.2, 2.5),
]:
    theta = p0 * (p1 - p) / (p * (p1 - p0))
    if abs(1.0 / p - (theta / p0 + (1.0 - theta) / p1)) > 1e-12:
        optimal_const_ok = False
    gamma = (((2 * K * C0) ** p0) / ((2 * K * C1) ** p1)) ** (1.0 / (p1 - p0))
    termA = ((2 * K * C0) ** p0) / (gamma ** (p - p0))
    termB = ((2 * K * C1) ** p1) / (gamma ** (p - p1))
    target = ((2 * K) ** p) * (C0 ** (p * theta)) * (C1 ** (p * (1.0 - theta)))
    if abs(termA - target) > 1e-9 * target or abs(termB - target) > 1e-9 * target:
        optimal_const_ok = False

out = {
    "all_checks_pass": bool(found == len(REQUIRED_THEOREMS) and no_sorry and no_axiom and layer_cake_ok and optimal_const_ok),
    "lean_theorems_found": found,
    "layer_cake_exact_ok": layer_cake_ok,
    "optimal_marcinkiewicz_const_ok": optimal_const_ok,
}
print(json.dumps(out))
