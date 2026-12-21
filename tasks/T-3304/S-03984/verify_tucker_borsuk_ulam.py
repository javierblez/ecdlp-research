#!/usr/bin/env python3
"""Independent empirical verifier for TuckerBorsukUlam.lean (Tucker 1945, Borsuk-Ulam S1/S2 1933, Lusternik-Schnirelmann 1930)."""

import json
import math
import pathlib
import random
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN = WORK / "TuckerBorsukUlam.lean"
src = LEAN.read_text(encoding="utf-8")

REQUIRED_THMS = [
    "tucker_2d",
    "borsuk_ulam_S1",
    "lusternik_schnirelmann_S1",
    "borsuk_ulam_S2",
    "no_odd_map_S2_to_S1",
    "lusternik_schnirelmann_S2",
]

clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--.*", "", clean)
has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
has_axiom = bool(re.search(r"^\s*axiom\b", clean, flags=re.M))
present = [t for t in REQUIRED_THMS if re.search(rf"\b(theorem|lemma)\s+{t}\b", clean)]

# 1. Test 2D Tucker's Lemma across 25 random boundary-antipodal labelings of [-N, N]^2 (N = 4)
rng = random.Random(2026)
N = 4
tucker_trials_ok = True
for _ in range(25):
    c = {}
    for x in range(-N, N + 1):
        for y in range(-N, N + 1):
            if (x, y) in c:
                continue
            val = rng.randrange(4)
            c[(x, y)] = val
            if max(abs(x), abs(y)) == N:
                c[(-x, -y)] = (val + 2) % 4
    found = False
    for x in range(-N, N):
        for y in range(-N, N):
            verts = [(x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)]
            edges = [
                (verts[0], verts[1]),
                (verts[1], verts[2]),
                (verts[0], verts[2]),
                (verts[2], verts[3]),
                (verts[3], verts[0]),
            ]
            for u, v in edges:
                if c[u] == (c[v] + 2) % 4:
                    found = True
                    break
            if found:
                break
        if found:
            break
    if not found:
        tucker_trials_ok = False
        break


# 2. Verify sqToHemi unit-sphere & boundary-antipodal properties numerically
def sq_to_hemi(u, v):
    r = max(abs(u), abs(v))
    m = math.hypot(u, v)
    if m == 0.0:
        return (0.0, 0.0, 1.0)
    return (r * u / m, r * v / m, math.sqrt(max(0.0, 1.0 - r * r)))


sq_hemi_ok = True
for iu in range(-4, 5):
    for iv in range(-4, 5):
        u, v = iu / 4.0, iv / 4.0
        x, y, z = sq_to_hemi(u, v)
        if abs(x * x + y * y + z * z - 1.0) > 1e-12:
            sq_hemi_ok = False
        if max(abs(u), abs(v)) == 1.0:
            x2, y2, z2 = sq_to_hemi(-u, -v)
            if abs(x + x2) > 1e-12 or abs(y + y2) > 1e-12 or abs(z + z2) > 1e-12:
                sq_hemi_ok = False

all_ok = (
    not has_sorry
    and not has_axiom
    and len(present) == len(REQUIRED_THMS)
    and tucker_trials_ok
    and sq_hemi_ok
)

print(
    json.dumps(
        {
            "file": LEAN.name,
            "bytes": len(src.encode("utf-8")),
            "theorems_checked": len(present),
            "theorems_required": len(REQUIRED_THMS),
            "no_sorry_or_axiom": (not has_sorry and not has_axiom),
            "tucker_2d_trials_ok": tucker_trials_ok,
            "sq_to_hemi_ok": sq_hemi_ok,
            "all_checks_pass": all_ok,
        }
    )
)
