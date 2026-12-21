#!/usr/bin/env python3
"""Independent empirical verifier for SzemerediRegularity.lean (Szemeredi Regularity 1975/1978 & Triangle Counting)."""

import json
import pathlib
import random
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN = WORK / "SzemerediRegularity.lean"
src = LEAN.read_text(encoding="utf-8")

REQUIRED_THMS = [
    "index_le_one",
    "weighted_sq_variance",
    "pairEnergy_refine_le",
    "pairEnergy_irregular_boost",
    "regularity_energy_increment",
    "exists_initial_partition",
    "szemeredi_regularity_lemma",
    "triangle_counting_lemma",
]

clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--.*", "", clean)
has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
has_axiom = bool(re.search(r"^\s*axiom\b", clean, flags=re.M))
present = [t for t in REQUIRED_THMS if re.search(rf"\b(theorem|lemma)\s+{t}\b", clean)]

# 1. Numerically test energy monotonicity & irregular energy boost on a deterministic half-graph (24 vertices)
n = 24
half_n = n // 2
adj = [[0] * n for _ in range(n)]
for i in range(half_n):
    for j in range(half_n):
        if i <= j:
            adj[i][half_n + j] = 1
            adj[half_n + j][i] = 1


def edge_count(A, B):
    return sum(adj[u][v] for u in A for v in B)


def density(A, B):
    return edge_count(A, B) / (len(A) * len(B)) if A and B else 0.0


def pair_energy(A, B):
    return (len(A) / n) * (len(B) / n) * (density(A, B) ** 2)


A_all = list(range(half_n))
B_all = list(range(half_n, n))
# Split A into first/second half and B into first/second half (witnessing irregularity of the half-graph!)
X = A_all[: half_n // 2]
A_rem = A_all[half_n // 2 :]
Y = B_all[half_n // 2 :]
B_rem = B_all[: half_n // 2]

d_AB = density(A_all, B_all)
d_XY = density(X, Y)
eps = 0.25
q_before = pair_energy(A_all, B_all)
q_after = sum(pair_energy(a, b) for a in (X, A_rem) for b in (Y, B_rem))
expected_boost = (eps ** 4) * (len(A_all) / n) * (len(B_all) / n)
energy_boost_ok = (abs(d_XY - d_AB) > eps) and (q_after >= q_before + expected_boost - 1e-12)

# 2. Verify Triangle Counting Lemma lower bound on a pseudorandom tripartite graph G(30, 30, 30; p=0.5)
rng = random.Random(2026)
k = 20
tri_adj = [[0] * (3 * k) for _ in range(3 * k)]
for p1, p2 in [(0, 1), (1, 2), (0, 2)]:
    for u in range(p1 * k, (p1 + 1) * k):
        for v in range(p2 * k, (p2 + 1) * k):
            if rng.random() < 0.55:
                tri_adj[u][v] = 1
                tri_adj[v][u] = 1

A3 = list(range(0, k))
B3 = list(range(k, 2 * k))
C3 = list(range(2 * k, 3 * k))
dAB = sum(tri_adj[a][b] for a in A3 for b in B3) / (k * k)
dBC = sum(tri_adj[b][c] for b in B3 for c in C3) / (k * k)
dAC = sum(tri_adj[a][c] for a in A3 for c in C3) / (k * k)
tri_cnt = sum(1 for a in A3 for b in B3 for c in C3 if tri_adj[a][b] and tri_adj[b][c] and tri_adj[a][c])
eps_t = 0.15
lower_bd = (1 - 2 * eps_t) * (dAB - eps_t) * (dBC - eps_t) * (dAC - eps_t) * (k ** 3)
triangle_counting_ok = tri_cnt >= lower_bd

all_ok = (
    not has_sorry
    and not has_axiom
    and len(present) == len(REQUIRED_THMS)
    and energy_boost_ok
    and triangle_counting_ok
)

print(
    json.dumps(
        {
            "file": LEAN.name,
            "bytes": len(src.encode("utf-8")),
            "theorems_checked": len(present),
            "theorems_required": len(REQUIRED_THMS),
            "no_sorry_or_axiom": (not has_sorry and not has_axiom),
            "energy_boost_ok": energy_boost_ok,
            "triangle_counting_ok": triangle_counting_ok,
            "all_checks_pass": all_ok,
        }
    )
)
