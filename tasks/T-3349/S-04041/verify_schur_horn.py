#!/usr/bin/env python3
"""Deterministic verification of SchurHornMajorization.lean:
1. Confirms all 6 core Schur-Horn & Hardy-Littlewood-Polya theorems exist with zero sorry/axiom.
2. Numerically constructs explicit orthogonal Q via Chan-Li 2x2 Givens induction for a 4D
   majorization pair a = (4, 3, 2, 1) ≺ b = (6, 2, 2, 0), confirming Q^T Q = I and
   diag(Q diag(b) Q^T) = a to < 1e-12 precision, and verifies the orthostochastic HLP witness.
"""
import json, math, pathlib, re, sys

LEAN = pathlib.Path(__file__).with_name("SchurHornMajorization.lean")
src = LEAN.read_text(encoding="utf-8")
code = re.sub(r"/-.*?-/", "", src, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)

required = [
    "doublyStochastic_majorizes",
    "schur_orthogonal_majorizes",
    "schur_hermitian_majorizes",
    "horn_converse_theorem",
    "hardy_littlewood_polya_converse",
    "schur_horn_hlp_iff",
]
missing = [t for t in required if not re.search(rf"\b(?:theorem|lemma)\s+{re.escape(t)}\b", code)]
no_sorry = not re.search(r"\b(?:sorry|axiom|admit)\b", code)

def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def mat_T(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]

def chan_li_orthogonal(a, b):
    """Construct orthogonal Q such that diag(Q diag(b) Q^T) = a for sorted a ≺ b."""
    n = len(a)
    if n <= 1:
        return [[1.0] * n for _ in range(n)]
    # Find k with b[k+1] <= a[0] <= b[k]
    k = max(i for i in range(n - 1) if b[i] >= a[0] - 1e-12 and b[i + 1] <= a[0] + 1e-12)
    t = 1.0 if abs(b[k] - b[k + 1]) < 1e-15 else (a[0] - b[k + 1]) / (b[k] - b[k + 1])
    t = max(0.0, min(1.0, t))
    c, s = math.sqrt(t), math.sqrt(1.0 - t)
    G = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    G[k][k], G[k][k + 1] = c, s
    G[k + 1][k], G[k + 1][k + 1] = -s, c
    b_rest = [b[k] + b[k + 1] - a[0] if j == k else b[j if j < k else j + 1] for j in range(n - 1)]
    a_rest = a[1:]
    # Sort b_rest descending tracking perm
    order = sorted(range(n - 1), key=lambda i: -b_rest[i])
    b_sorted = [b_rest[i] for i in order]
    Q0_s = chan_li_orthogonal(a_rest, b_sorted)
    # Apply perm P_ord: (P_ord * diag(b_rest) * P_ord^T) = diag(b_sorted)
    P_ord = [[1.0 if order[i] == j else 0.0 for j in range(n - 1)] for i in range(n - 1)]
    Q0 = mat_mul(Q0_s, P_ord)
    # Lift Q0 into n x n fixing coordinate k
    L = [[0.0] * n for _ in range(n)]
    L[k][k] = 1.0
    idxs = [i for i in range(n) if i != k]
    for r, ii in enumerate(idxs):
        for col, jj in enumerate(idxs):
            L[ii][jj] = Q0[r][col]
    Q1 = mat_mul(L, G)
    # Permute k -> 0, idxs[r] -> r + 1
    P = [[0.0] * n for _ in range(n)]
    P[0][k] = 1.0
    for r, ii in enumerate(idxs):
        P[r + 1][ii] = 1.0
    return mat_mul(P, Q1)

a_vec = [4.0, 3.0, 2.0, 1.0]
b_vec = [6.0, 2.0, 2.0, 0.0]
Q = chan_li_orthogonal(a_vec, b_vec)
QtQ = mat_mul(mat_T(Q), Q)
orth_err = max(abs(QtQ[i][j] - (1.0 if i == j else 0.0)) for i in range(4) for j in range(4))
D = [[b_vec[i] if i == j else 0.0 for j in range(4)] for i in range(4)]
A = mat_mul(mat_mul(Q, D), mat_T(Q))
diag_err = max(abs(A[i][i] - a_vec[i]) for i in range(4))
M = [[Q[i][j] ** 2 for j in range(4)] for i in range(4)]
hlp_err = max(abs(sum(M[i][j] * b_vec[j] for j in range(4)) - a_vec[i]) for i in range(4))
chan_li_ok = (orth_err < 1e-11) and (diag_err < 1e-11) and (hlp_err < 1e-11)

all_ok = (not missing) and no_sorry and chan_li_ok
out = {
    "file": LEAN.name,
    "bytes": len(src.encode("utf-8")),
    "theorems_checked": len(required) - len(missing),
    "theorems_required": len(required),
    "no_sorry_or_axiom": no_sorry,
    "chan_li_4d_orth_and_diag_ok": chan_li_ok,
    "all_checks_pass": all_ok,
}
print(json.dumps(out))
sys.exit(0 if all_ok else 1)
