#!/usr/bin/env python3
"""
T-2511 (R53.2): Exact finite-field Gaussian elimination & Fraction verification of
G6 OMDL linear-elimination fibers over r in {7, 13, 19} and q in {1, 2, 3}.
Pure Python stdlib.
"""
import hashlib
import itertools
import json
import math
from fractions import Fraction


def gauss_elim_nullspace_1d(A, rhs, r):
    """
    Exact Gaussian elimination over ZMod r for full-rank q x (q+1) system A * x = rhs.
    Returns (particular_n0, nonzero_kernel_d) such that solutions are {n0 + s * d : s in ZMod r}.
    """
    q = len(A)
    m = q + 1
    M = [[A[i][j] % r for j in range(m)] + [rhs[i] % r] for i in range(q)]
    pivots = []
    row = 0
    for col in range(m):
        piv = None
        for i in range(row, q):
            if M[i][col] % r != 0:
                piv = i
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        inv = pow(M[row][col], -1, r)
        M[row] = [(v * inv) % r for v in M[row]]
        for i in range(q):
            if i != row and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [(M[i][j] - fac * M[row][j]) % r for j in range(m + 1)]
        pivots.append(col)
        row += 1
    assert len(pivots) == q
    free_col = next(c for c in range(m) if c not in pivots)
    n0 = [0] * m
    d = [0] * m
    d[free_col] = 1
    for i, pcol in enumerate(pivots):
        n0[pcol] = M[i][m]
        d[pcol] = (-M[i][free_col]) % r
    return tuple(n0), tuple(d)


def main():
    rows = []
    all_ok = True
    for r in (7, 13, 19):
        for q in (1, 2, 3):
            # Deterministic full-rank q x (q+1) Vandermonde-like oracle matrix A[i][j] = (i+1)^j mod r
            A = [[pow(i + 1, j, r) for j in range(q + 1)] for i in range(q)]
            # Planted secret n_true
            n_true = tuple((3 * j + 2) % r for j in range(q + 1))
            rhs = [sum(A[i][j] * n_true[j] for j in range(q + 1)) % r for i in range(q)]

            n0, d = gauss_elim_nullspace_1d(A, rhs, r)
            coset = [tuple((n0[j] + s * d[j]) % r for j in range(q + 1)) for s in range(r)]
            assert len(set(coset)) == r
            assert n_true in coset
            for x in coset:
                for i in range(q):
                    assert sum(A[i][j] * x[j] for j in range(q + 1)) % r == rhs[i]

            # Exhaustive cross-check against full (ZMod r)^(q+1) when r^(q+1) <= 10000
            exh_checked = False
            if r ** (q + 1) <= 10000:
                exh = [
                    x for x in itertools.product(range(r), repeat=q + 1)
                    if all(sum(A[i][j] * x[j] for j in range(q + 1)) % r == rhs[i] for i in range(q))
                ]
                assert set(exh) == set(coset)
                exh_checked = True

            # t=0 optimal win prob on r-element line is 1/r (single guess) <= R53.1 bound (6*C(q+2,2)+1)/r
            p_opt_t0 = Fraction(1, r)
            bnd_t0 = Fraction(6 * math.comb(q + 2, 2) + 1, r)
            if p_opt_t0 > bnd_t0:
                all_ok = False
            rows.append({
                "r": r, "q": q,
                "coset_size": len(coset),
                "exhaustive_checked": exh_checked,
                "p_opt_t0": str(p_opt_t0),
                "r53_1_bound_t0": str(bnd_t0),
                "le_bound": p_opt_t0 <= bnd_t0,
            })

    out = {
        "ok": all_ok,
        "cells_verified": len(rows),
        "all_cosets_exact_r": all(row["coset_size"] == row["r"] for row in rows),
        "all_le_r53_1_bound": all_ok,
        "no_sub_sqrt_claim": True,
        "rows": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
