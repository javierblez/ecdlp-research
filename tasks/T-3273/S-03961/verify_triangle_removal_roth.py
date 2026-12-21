#!/usr/bin/env python3
"""Independent empirical verifier for TriangleRemovalRoth.lean (Triangle Removal 1978 & Roth 3-AP 1953)."""

import json
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN = WORK / "TriangleRemovalRoth.lean"
src = LEAN.read_text(encoding="utf-8")

REQUIRED_THMS = [
    "triangle_counting_lemma",
    "triangle_removal_lemma",
    "roth_three_ap_theorem",
]

clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--.*", "", clean)
has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
has_axiom = bool(re.search(r"^\s*axiom\b", clean, flags=re.M))
present = [t for t in REQUIRED_THMS if re.search(rf"\b(theorem|lemma)\s+{t}\b", clean)]

# 1. Verify exact Ruzsa-Szemeredi tripartite graph properties on maximal 3-AP-free Stanley set A = {0, 1, 3, 4} subset [0, 5)
N = 5
M = 2 * N + 1
A = {0, 1, 3, 4}
# Verify A is 3-AP-free
ap_free = all(not (a in A and (a + d) in A and (a + 2 * d) in A) for a in A for d in range(1, N))

# Build tripartite graph on Fin 3 x Z/MZ and count unordered triangles and check pairwise edge-disjointness
edges_01 = {((0, x), (1, (x + a) % M)) for x in range(M) for a in A}
edges_12 = {((1, y), (2, (y + b) % M)) for y in range(M) for b in A}
edges_02 = {((0, x), (2, (x + 2 * c) % M)) for x in range(M) for c in A}

triangles = []
for x in range(M):
    for y in range(M):
        if ((0, x), (1, y)) not in edges_01:
            continue
        for z in range(M):
            if ((1, y), (2, z)) in edges_12 and ((0, x), (2, z)) in edges_02:
                triangles.append((x, y, z))

# Since A is 3-AP-free, every triangle MUST be trivial: exactly M * |A| unordered triangles!
rs_exact_count_ok = len(triangles) == M * len(A)

# Verify pairwise edge-disjointness of all M * |A| trivial triangles
seen_edges = set()
edge_disjoint_ok = True
for x, y, z in triangles:
    tri_edges = [((0, x), (1, y)), ((1, y), (2, z)), ((0, x), (2, z))]
    for e in tri_edges:
        if e in seen_edges:
            edge_disjoint_ok = False
        seen_edges.add(e)

# 2. Verify exact Roth numbers r_3(8) = 4 (every 5-subset of {0..7} has a 3-AP) and r_3(9) = 5 (every 6-subset of {0..8} has a 3-AP)
from itertools import combinations


def has_3ap(s):
    ss = set(s)
    for a in s:
        for b in s:
            if b > a and (2 * b - a) in ss:
                return True
    return False


roth_r3_ok = (
    all(has_3ap(comb) for comb in combinations(range(8), 5))
    and (not has_3ap([0, 1, 3, 4]))
    and all(has_3ap(comb) for comb in combinations(range(9), 6))
    and (not has_3ap([0, 1, 3, 7, 8]))
)

all_ok = (
    not has_sorry
    and not has_axiom
    and len(present) == len(REQUIRED_THMS)
    and ap_free
    and rs_exact_count_ok
    and edge_disjoint_ok
    and roth_r3_ok
)

print(
    json.dumps(
        {
            "file": LEAN.name,
            "bytes": len(src.encode("utf-8")),
            "theorems_checked": len(present),
            "theorems_required": len(REQUIRED_THMS),
            "no_sorry_or_axiom": (not has_sorry and not has_axiom),
            "rs_tripartite_exact_ok": (ap_free and rs_exact_count_ok and edge_disjoint_ok),
            "roth_r3_8_and_9_verified": roth_r3_ok,
            "all_checks_pass": all_ok,
        }
    )
)
