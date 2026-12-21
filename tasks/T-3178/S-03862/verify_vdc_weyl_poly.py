#!/usr/bin/env python3
"""Empirical verifier for VanDerCorputWeylDifferencing.lean (Van der Corput & Weyl Polynomial Differencing)."""

import cmath
import json
import math
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_TEXT = (WORK / "VanDerCorputWeylDifferencing.lean").read_text(encoding="utf-8")

REQUIRED_THEOREMS = [
    "weylSum_linear_irrational",
    "van_der_corput_inequality",
    "van_der_corput_weyl_sums",
    "van_der_corput_weyl_all",
    "polyDiff_natDegree_and_leadingCoeff",
    "weyl_polynomial_exp_sum_tendsto",
    "weyl_monomial_exp_sum_tendsto",
    "weyl_quadratic_exp_sum_tendsto",
]

found = sum(
    1 for name in REQUIRED_THEOREMS
    if re.search(rf"\b(?:theorem|lemma)\s+{re.escape(name)}\b", LEAN_TEXT)
)
no_sorry = not re.search(r"\b(?:sorry|admit)\b", LEAN_TEXT)
no_axiom = not re.search(r"^\s*axiom\s+", LEAN_TEXT, re.MULTILINE)


def e_char(t: float) -> complex:
    return cmath.exp(2j * math.pi * t)


# 1. Exact Van der Corput inequality test across multiple unit-modulus sequences & (N, H)
vdc_ok = True
for N, H in [(20, 4), (50, 7), (100, 12)]:
    for phase in [
        lambda n: math.sqrt(2.0) * n * n + 0.3 * n,
        lambda n: math.pi * (n ** 3) * 0.1 + 0.7 * n,
        lambda n: 0.17 * n,
    ]:
        z = [e_char(phase(n)) for n in range(N)]
        lhs = abs(sum(z)) ** 2
        inner = N + 2.0 * sum(
            (1.0 - h / H) * sum(z[n + h] * z[n].conjugate() for n in range(N - h)).real
            for h in range(1, H)
        )
        rhs = ((N + H) / H) * inner
        if lhs > rhs + 1e-9:
            vdc_ok = False


# 2. Exact polynomial forward difference degree drop & leading coeff for d = 2..5
def poly_eval(coeffs, x):
    return sum(c * (x ** i) for i, c in enumerate(coeffs))


def poly_diff(coeffs, h):
    d = len(coeffs) - 1
    out_c = [0.0] * (d + 1)
    for j, c in enumerate(coeffs):
        for k in range(j + 1):
            out_c[k] += c * math.comb(j, k) * (h ** (j - k))
        out_c[j] -= c
    return out_c


poly_diff_ok = True
for d in [2, 3, 4, 5]:
    alpha = math.sqrt(d + 1.0)
    coeffs = [0.25 * (i + 1) for i in range(d)] + [alpha]
    for h in [1, 3]:
        diff_c = poly_diff(coeffs, h)
        if abs(diff_c[d]) > 1e-11:
            poly_diff_ok = False
        if abs(diff_c[d - 1] - d * h * alpha) > 1e-11:
            poly_diff_ok = False

# 3. Weyl polynomial exponential sum cancellation for degrees 1, 2, 3, 4
weyl_poly_ok = True
N = 4000
for d, alpha in [(1, math.sqrt(2.0)), (2, math.sqrt(3.0)), (3, math.sqrt(5.0)), (4, math.sqrt(7.0))]:
    val = abs(sum(e_char(alpha * (n ** d) + 0.13 * n) for n in range(N)) / N)
    if val > 0.08:
        weyl_poly_ok = False

out = {
    "all_checks_pass": bool(
        found == len(REQUIRED_THEOREMS) and no_sorry and no_axiom and vdc_ok and poly_diff_ok and weyl_poly_ok
    ),
    "lean_theorems_found": found,
    "vdc_inequality_ok": vdc_ok,
    "poly_diff_degree_drop_ok": poly_diff_ok,
    "weyl_poly_sums_ok": weyl_poly_ok,
}
print(json.dumps(out))
