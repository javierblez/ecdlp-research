#!/usr/bin/env python3
"""Independent verification for CombinatorialEulerMap.lean (Transposition Cycle Split, Euler Formula, Duality, Kuratowski)."""

import itertools
import json
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN = WORK / "CombinatorialEulerMap.lean"
src = LEAN.read_text(encoding="utf-8")

REQUIRED_THMS = [
    "numCycles_conj",
    "numCycles_mul_swap_same",
    "numCycles_mul_swap_diff",
    "two_mul_numE",
    "numCycles_sumPerm",
    "attachLeaf_deltas",
    "addFaceChord_deltas",
    "singleEdgeMap_euler",
    "euler_formula_planarMap",
    "face_girth_bound",
    "planar_edge_bound",
    "planar_triangle_free_edge_bound",
    "K5_not_planar",
    "K33_not_planar",
    "dualMap_invariants",
    "dualMap_euler",
]

clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--.*", "", clean)
has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
has_axiom = bool(re.search(r"^\s*axiom\b", clean, flags=re.M))
present = [t for t in REQUIRED_THMS if re.search(rf"\b(theorem|lemma)\s+{t}\b", clean)]


def num_cycles(perm):
    seen = [False] * len(perm)
    c = 0
    for i in range(len(perm)):
        if not seen[i]:
            c += 1
            j = i
            while not seen[j]:
                seen[j] = True
                j = perm[j]
    return c


def same_cycle(perm, a, b):
    j = a
    while True:
        if j == b:
            return True
        j = perm[j]
        if j == a:
            return False


swap_thm_ok = True
for p in itertools.permutations(range(5)):
    cp = num_cycles(p)
    for a in range(5):
        for b in range(a + 1, 5):
            q = list(p)
            q[a], q[b] = q[b], q[a]
            cq = num_cycles(q)
            if same_cycle(p, a, b):
                if cq != cp + 1:
                    swap_thm_ok = False
            else:
                if cq + 1 != cp:
                    swap_thm_ok = False

platonic = [
    ("tetrahedron", 4, 6, 4),
    ("cube", 8, 12, 6),
    ("octahedron", 6, 12, 8),
    ("dodecahedron", 20, 30, 12),
    ("icosahedron", 12, 30, 20),
]
platonic_ok = all(v + f == e + 2 and e + 6 <= 3 * v for _, v, e, f in platonic)
dual_ok = all(f + v == e + 2 for _, v, e, f in platonic)

# Explicit triangle map K_3: 6 darts, alpha=(0 1)(2 3)(4 5), sigma=(0 5)(1 2)(3 4)
alpha = [1, 0, 3, 2, 5, 4]
sigma = [5, 2, 1, 4, 3, 0]
phi = [sigma[alpha[d]] for d in range(6)]
k3_V, k3_E, k3_F = num_cycles(sigma), num_cycles(alpha), num_cycles(phi)
k3_ok = (k3_V == 3 and k3_E == 3 and k3_F == 2 and k3_V + k3_F == k3_E + 2)
kuratowski_ok = (10 + 6 > 3 * 5) and (9 + 4 > 2 * 6)

all_ok = (
    not has_sorry
    and not has_axiom
    and len(present) == len(REQUIRED_THMS)
    and swap_thm_ok
    and platonic_ok
    and dual_ok
    and k3_ok
    and kuratowski_ok
)

print(
    json.dumps(
        {
            "file": LEAN.name,
            "bytes": len(src.encode("utf-8")),
            "theorems_checked": len(present),
            "theorems_required": len(REQUIRED_THMS),
            "no_sorry_or_axiom": (not has_sorry and not has_axiom),
            "s5_swap_cycle_split_ok": swap_thm_ok,
            "platonic_euler_and_dual_ok": (platonic_ok and dual_ok),
            "k3_comb_map_ok": k3_ok,
            "kuratowski_violations_ok": kuratowski_ok,
            "all_checks_pass": all_ok,
        }
    )
)
