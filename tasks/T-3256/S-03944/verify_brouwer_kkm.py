#!/usr/bin/env python3
"""Empirical verifier for BrouwerKKMSimplex.lean (Kuhn Triangulation, Odd-Parity Sperner, KKM 1929, Brouwer 1911)."""

import itertools
import json
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_TEXT = (WORK / "BrouwerKKMSimplex.lean").read_text(encoding="utf-8")

REQUIRED_THEOREMS = [
    "isCompact_simplex",
    "baryPoint_mem_simplex",
    "KuhnSimplex.baryPoint_dist_le",
    "not_isDoor_of_nonTop_bdry",
    "kuhnPivot_ne",
    "kuhnPivot_not_bdry",
    "kuhnPivot_involutive",
    "kuhnPivot_isDoor",
    "kuhn_sperner_odd",
    "exists_panchromatic_kuhnSimplex",
    "kkm_theorem",
    "brouwer_fixed_point_simplex",
]

found = sum(
    1 for name in REQUIRED_THEOREMS
    if re.search(rf"\b(?:theorem|lemma)\s+{re.escape(name)}\b", LEAN_TEXT)
)
no_sorry = not re.search(r"\b(?:sorry|admit)\b", LEAN_TEXT)
no_axiom = not re.search(r"^\s*axiom\s+", LEAN_TEXT, re.MULTILINE)


def bary(n, M, w):
    pad = [0] + list(w) + [M]
    return [pad[i + 1] - pad[i] for i in range(n + 1)]


def kuhn_simplices(n, M):
    simplices = []
    for u in itertools.combinations_with_replacement(range(M), n):
        for perm in itertools.permutations(range(n)):
            inv = [0] * n
            for pos, val in enumerate(perm):
                inv[val] = pos
            ok = True
            for i in range(n):
                for j in range(i + 1, n):
                    if u[i] == u[j] and not (inv[j] < inv[i]):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                verts = []
                for r in range(n + 1):
                    verts.append(tuple(u[j] + (1 if inv[j] < r else 0) for j in range(n)))
                simplices.append(verts)
    return simplices


# 1. Verify Kuhn simplex count = M^n and Sperner odd-parity for (n=2, M=4) and (n=3, M=3)
kuhn_sperner_ok = True
for n, M in [(1, 5), (2, 4), (3, 3)]:
    simps = kuhn_simplices(n, M)
    if len(simps) != M ** n:
        kuhn_sperner_ok = False
    # Deterministic Sperner coloring: first/last/hash-chosen coordinate with bary > 0
    for mode in [0, 1, 2]:
        pan = 0
        for verts in simps:
            cols = set()
            for w in verts:
                b = bary(n, M, w)
                pos_idx = [i for i, v in enumerate(b) if v > 0]
                if mode == 0:
                    c = pos_idx[0]
                elif mode == 1:
                    c = pos_idx[-1]
                else:
                    c = pos_idx[(sum((k + 1) * x for k, x in enumerate(w)) + 3) % len(pos_idx)]
                cols.add(c)
            if len(cols) == n + 1:
                pan += 1
        if pan % 2 != 1:
            kuhn_sperner_ok = False

# 2. Verify KKM / Brouwer fixed point on 2-simplex via fixed-point iteration on a contraction-like simplex map
x = [0.2, 0.3, 0.5]
for _ in range(200):
    raw = [0.2 + 0.5 * x[1] ** 2, 0.3 + 0.4 * x[2], 0.5 + 0.3 * x[0]]
    s = sum(raw)
    x = [v / s for v in raw]
raw = [0.2 + 0.5 * x[1] ** 2, 0.3 + 0.4 * x[2], 0.5 + 0.3 * x[0]]
s = sum(raw)
fx = [v / s for v in raw]
brouwer_fp_ok = max(abs(a - b) for a, b in zip(x, fx)) < 1e-10 and abs(sum(x) - 1.0) < 1e-12

out = {
    "all_checks_pass": bool(found == len(REQUIRED_THEOREMS) and no_sorry and no_axiom and kuhn_sperner_ok and brouwer_fp_ok),
    "lean_theorems_found": found,
    "kuhn_sperner_odd_ok": kuhn_sperner_ok,
    "brouwer_simplex_fp_ok": brouwer_fp_ok,
}
print(json.dumps(out))
