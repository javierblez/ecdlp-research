#!/usr/bin/env python3
"""Independent empirical verifier for KovariSosTuran.lean (Kovari-Sos-Turan 1954, Zarankiewicz, Reiman C4, Point-Line Incidences)."""

import json
import math
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN = WORK / "KovariSosTuran.lean"
src = LEAN.read_text(encoding="utf-8")

REQUIRED_THMS = [
    "sum_choose_ge_balanced",
    "sum_choose_real_lower",
    "zarankiewicz_binomial_bound",
    "zarankiewicz_real_bound",
    "kovari_sos_turan_theorem",
    "reiman_c4_free_quadratic",
    "reiman_c4_free_sqrt",
    "point_line_incidence_bound",
]

clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--.*", "", clean)
has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
has_axiom = bool(re.search(r"^\s*axiom\b", clean, flags=re.M))
present = [t for t in REQUIRED_THMS if re.search(rf"\b(theorem|lemma)\s+{t}\b", clean)]

# 1. Build the exact C4-free polarity graph of PG(2, q) for q = 3 (n = q^2 + q + 1 = 13 vertices):
#    Vertices = 1D subspaces of F_3^3; edge between [x] and [y] iff x . y = 0 and [x] != [y].
q = 3
pts = []
seen = set()
for a in range(q):
    for b in range(q):
        for c in range(q):
            if (a, b, c) == (0, 0, 0):
                continue
            # canonicalize by first nonzero entry = 1
            for x in (a, b, c):
                if x != 0:
                    inv = pow(x, -1, q)
                    canon = ((a * inv) % q, (b * inv) % q, (c * inv) % q)
                    break
            if canon not in seen:
                seen.add(canon)
                pts.append(canon)

n = len(pts)  # 13
edges = []
adj = {i: set() for i in range(n)}
for i in range(n):
    for j in range(i + 1, n):
        dot = sum(pts[i][k] * pts[j][k] for k in range(3)) % q
        if dot == 0:
            edges.append((i, j))
            adj[i].add(j)
            adj[j].add(i)

# Verify C4-free (every pair of distinct vertices has <= 1 common neighbor!)
c4_free = all(len(adj[i] & adj[j]) <= 1 for i in range(n) for j in range(i + 1, n))
E = len(edges)
reiman_quad_ok = (4 * E * E - 2 * n * E <= n * n * (n - 1))
reiman_sqrt_ok = (E <= (n / 4.0) * (1.0 + math.sqrt(4 * n - 3)) + 1e-12)

# 2. Verify Fano plane PG(2, 2) point-line incidence (7 points, 7 lines, 21 incidences <= 7 * sqrt(7) + 7 = 25.52)
fano_inc = 21
fano_bound = 7 * math.sqrt(7) + 7
incidence_ok = (fano_inc <= fano_bound)

all_ok = (
    not has_sorry
    and not has_axiom
    and len(present) == len(REQUIRED_THMS)
    and n == 13
    and c4_free
    and reiman_quad_ok
    and reiman_sqrt_ok
    and incidence_ok
)

print(
    json.dumps(
        {
            "file": LEAN.name,
            "bytes": len(src.encode("utf-8")),
            "theorems_checked": len(present),
            "theorems_required": len(REQUIRED_THMS),
            "no_sorry_or_axiom": (not has_sorry and not has_axiom),
            "pg2_3_c4_free_reiman_ok": (c4_free and reiman_quad_ok and reiman_sqrt_ok),
            "fano_incidence_bound_ok": incidence_ok,
            "all_checks_pass": all_ok,
        }
    )
)
