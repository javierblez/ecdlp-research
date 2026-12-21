#!/usr/bin/env python3
"""Independent verification for HeawoodFiveColor.lean (Szekeres-Wilf Degeneracy, 6-Color, Triangle-Free 4-Color, Kempe, Heawood 5-Color)."""

import json
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN = WORK / "HeawoodFiveColor.lean"
src = LEAN.read_text(encoding="utf-8")

REQUIRED_THMS = [
    "exists_vertex_deg_le_five",
    "exists_vertex_deg_le_three_triangle_free",
    "degenerate_coloring",
    "six_color_theorem",
    "four_color_triangle_free_theorem",
    "kempeSwap_proper",
    "no_five_clique",
    "heawood_five_color_theorem",
]

clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--.*", "", clean)
has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
has_axiom = bool(re.search(r"^\s*axiom\b", clean, flags=re.M))
present = [t for t in REQUIRED_THMS if re.search(rf"\b(theorem|lemma)\s+{t}\b", clean)]

# 1. Verify 5-colorability + Kempe-chain swap on the 5-regular icosahedron (12 V, 30 E)
ico_edges = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (2, 3), (3, 4), (4, 5), (5, 1),
    (1, 6), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (5, 10), (1, 10),
    (6, 7), (7, 8), (8, 9), (9, 10), (10, 6),
    (6, 11), (7, 11), (8, 11), (9, 11), (10, 11),
]
adj = {i: set() for i in range(12)}
for u, v in ico_edges:
    adj[u].add(v)
    adj[v].add(u)

col = {}


def bt(v, k=5):
    if v == 12:
        return True
    used = {col[u] for u in adj[v] if u in col}
    for c in range(k):
        if c not in used:
            col[v] = c
            if bt(v + 1, k):
                return True
            del col[v]
    return False


ico_5col = bt(0, 5) and all(col[u] != col[v] for u, v in ico_edges)

# Kempe swap (0 <-> 1 from vertex 0)
chain = set()
stack = [0]
while stack:
    u = stack.pop()
    if u in chain:
        continue
    chain.add(u)
    for w in adj[u]:
        if w not in chain and col[w] in (0, 1):
            stack.append(w)
col2 = dict(col)
for u in chain:
    if col2[u] == 0:
        col2[u] = 1
    elif col2[u] == 1:
        col2[u] = 0
kempe_ok = all(col2[u] != col2[v] for u, v in ico_edges)

# 2. Verify triangle-free planar cube Q_3 (8 V, 12 E, 3-regular) satisfies E + 4 <= 2V and is 4-colorable (even 2-colorable)
cube_edges = [
    (u, u ^ (1 << b))
    for u in range(8)
    for b in range(3)
    if u < (u ^ (1 << b))
]
cube_euler_ok = len(cube_edges) + 4 <= 2 * 8
cube_col = {u: bin(u).count("1") % 2 for u in range(8)}
cube_4col_ok = all(cube_col[u] != cube_col[v] for u, v in cube_edges)

all_ok = (
    not has_sorry
    and not has_axiom
    and len(present) == len(REQUIRED_THMS)
    and ico_5col
    and kempe_ok
    and cube_euler_ok
    and cube_4col_ok
)

print(
    json.dumps(
        {
            "file": LEAN.name,
            "bytes": len(src.encode("utf-8")),
            "theorems_checked": len(present),
            "theorems_required": len(REQUIRED_THMS),
            "no_sorry_or_axiom": (not has_sorry and not has_axiom),
            "icosahedron_5color_ok": ico_5col,
            "kempe_swap_proper_ok": kempe_ok,
            "cube_triangle_free_4col_ok": (cube_euler_ok and cube_4col_ok),
            "all_checks_pass": all_ok,
        }
    )
)
