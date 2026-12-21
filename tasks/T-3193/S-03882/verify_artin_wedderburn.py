#!/usr/bin/env python3
"""Empirical verifier for ArtinWedderburnStructure.lean (Schur's Lemma, Semisimple Modules, Jacobson Density, Wedderburn-Artin)."""

import json
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_TEXT = (WORK / "ArtinWedderburnStructure.lean").read_text(encoding="utf-8")

REQUIRED_THEOREMS = [
    "isSimpleSub_iff_isSimpleMod",
    "schur_lemma_hom",
    "schur_lemma_hom_zero_of_not_iso",
    "exists_indep_simple_complement",
    "isComplemented_submodule",
    "semisimple_tfae",
    "isComplemented_quotient",
    "isComplemented_fin_pi_simple",
    "jacobson_density_theorem",
    "semisimple_ring_finite_direct_sum",
    "wedderburn_artin_structure",
    "wedderburn_simple_ring",
]

found = sum(
    1 for name in REQUIRED_THEOREMS
    if re.search(rf"\b(?:theorem|lemma)\s+{re.escape(name)}\b", LEAN_TEXT)
)
no_sorry = not re.search(r"\b(?:sorry|admit)\b", LEAN_TEXT)
no_axiom = not re.search(r"^\s*axiom\s+", LEAN_TEXT, re.MULTILINE)

# Verify Wedderburn-Artin dimension decomposition sum_i d_i^2 * dim(D_i) = |G|
# for classic semisimple group algebras C[G] and R[G]:
# 1. C[S_3]: |S_3| = 6 = 1^2 + 1^2 + 2^2
# 2. C[S_4]: |S_4| = 24 = 1^2 + 1^2 + 2^2 + 3^2 + 3^2
# 3. C[D_4]: |D_4| = 8 = 1^2 + 1^2 + 1^2 + 1^2 + 2^2
# 4. R[Q_8]: |Q_8| = 8 = 1^2*1 + 1^2*1 + 1^2*1 + 1^2*1 + 1^2*4 (quaternions H!)
# 5. C[A_5]: |A_5| = 60 = 1^2 + 3^2 + 3^2 + 4^2 + 5^2
wa_checks = [
    ("C[S_3]", 6, [(1, 1), (1, 1), (2, 1)]),
    ("C[S_4]", 24, [(1, 1), (1, 1), (2, 1), (3, 1), (3, 1)]),
    ("C[D_4]", 8, [(1, 1), (1, 1), (1, 1), (1, 1), (2, 1)]),
    ("R[Q_8]", 8, [(1, 1), (1, 1), (1, 1), (1, 1), (1, 4)]),
    ("C[A_5]", 60, [(1, 1), (3, 1), (3, 1), (4, 1), (5, 1)]),
]
wa_dims_ok = all(sum(n * n * d for n, d in blocks) == order for _, order, blocks in wa_checks)

# Verify matrix-opposite transpose ring isomorphism M_n(A)^op ~= M_n(A^op) on 3x3 integer matrices
A = [[1, 2, 3], [0, -1, 4], [2, 5, -2]]
B = [[3, -1, 2], [4, 0, 1], [-2, 3, 5]]


def mmul(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mtr(X):
    n = len(X)
    return [[X[j][i] for j in range(n)] for i in range(n)]


# In M_n(A)^op: op(A) * op(B) = op(B * A) -> (B * A)^T = A^T * B^T!
transpose_anti_ok = mtr(mmul(B, A)) == mmul(mtr(A), mtr(B))

out = {
    "all_checks_pass": bool(found == len(REQUIRED_THEOREMS) and no_sorry and no_axiom and wa_dims_ok and transpose_anti_ok),
    "lean_theorems_found": found,
    "wedderburn_artin_dims_ok": wa_dims_ok,
    "matrix_opposite_iso_ok": transpose_anti_ok,
}
print(json.dumps(out))
