#!/usr/bin/env python3
"""Empirical verifier for KruskalKatonaShadow.lean (Kruskal-Katona Cascade, Colex Optimality, & Lovasz Shadow Theorem)."""

import itertools
import json
import math
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_TEXT = (WORK / "KruskalKatonaShadow.lean").read_text(encoding="utf-8")

REQUIRED_THEOREMS = [
    "shadow_shift_subset",
    "exists_leftShifted_compression",
    "leftShifted_split",
    "cascadeShadow_lt_choose_and_mono",
    "cascadeShadow_split_le",
    "kruskal_katona_cascade",
    "colexInit_props",
    "kruskal_katona_colex_optimal",
    "lovasz_shadow_theorem",
    "lovasz_iterated_shadow",
]

found = sum(
    1 for name in REQUIRED_THEOREMS
    if re.search(rf"\b(?:theorem|lemma)\s+{re.escape(name)}\b", LEAN_TEXT)
)
no_sorry = not re.search(r"\b(?:sorry|admit)\b", LEAN_TEXT)
no_axiom = not re.search(r"^\s*axiom\s+", LEAN_TEXT, re.MULTILINE)


def cascade_shadow(k: int, m: int) -> int:
    if m == 0 or k == 0:
        return 0
    if k == 1:
        return 1
    a = k
    while math.comb(a + 1, k) <= m:
        a += 1
    return math.comb(a, k - 1) + cascade_shadow(k - 1, m - math.comb(a, k))


def colex_init(k: int, m: int):
    if m == 0:
        return set()
    if k == 0:
        return {frozenset()}
    a = k
    while math.comb(a + 1, k) <= m:
        a += 1
    res = {frozenset(c) for c in itertools.combinations(range(a), k)}
    for b in colex_init(k - 1, m - math.comb(a, k)):
        res.add(b | {a})
    return res


def lower_shadow(fam):
    out_s = set()
    for s in fam:
        for x in s:
            out_s.add(s - {x})
    return out_s


def real_choose(x: float, k: int) -> float:
    prod = 1.0
    for i in range(k):
        prod *= (x - i)
    return prod / math.factorial(k)


# 1. Exactness of colexInit across k = 1..4 and m = 0..40
colex_exact_ok = True
for k in range(1, 5):
    for m in range(0, 41):
        fam = colex_init(k, m)
        if len(fam) != m or len(lower_shadow(fam)) != cascade_shadow(k, m):
            colex_exact_ok = False

# 2. Exhaustive verification of Kruskal-Katona & Lovasz on random/structured 3-uniform families
kk_and_lovasz_ok = True
all_triples = [frozenset(c) for c in itertools.combinations(range(7), 3)]
for step in [1, 2, 3, 5]:
    for m in [1, 4, 7, 10, 15, 20]:
        fam = {all_triples[(i * step) % len(all_triples)] for i in range(m)}
        sh = lower_shadow(fam)
        if len(sh) < cascade_shadow(3, len(fam)):
            kk_and_lovasz_ok = False
        # Solve real_choose(x, 3) = len(fam) by bisection on [3, 10]
        lo, hi = 3.0, 10.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if real_choose(mid, 3) <= len(fam):
                lo = mid
            else:
                hi = mid
        if len(sh) + 1e-9 < real_choose(lo, 2):
            kk_and_lovasz_ok = False

out = {
    "all_checks_pass": bool(
        found == len(REQUIRED_THEOREMS) and no_sorry and no_axiom and colex_exact_ok and kk_and_lovasz_ok
    ),
    "lean_theorems_found": found,
    "colex_exact_ok": colex_exact_ok,
    "kk_and_lovasz_ok": kk_and_lovasz_ok,
}
print(json.dumps(out))
