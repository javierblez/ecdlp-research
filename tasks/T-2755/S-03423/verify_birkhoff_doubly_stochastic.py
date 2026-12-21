#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Birkhoff-von Neumann Doubly Stochastic Theorem (1946)."""
import itertools
import json


def find_positive_perm(A):
    n = len(A)
    for perm in itertools.permutations(range(n)):
        if all(A[i][perm[i]] > 1e-12 for i in range(n)):
            return perm
    return None


def birkhoff_decompose(A):
    n = len(A)
    R = [list(row) for row in A]
    terms = []
    while True:
        s = sum(R[0])
        if s <= 1e-12:
            break
        perm = find_positive_perm(R)
        assert perm is not None
        c = min(R[i][perm[i]] for i in range(n))
        assert c > 0
        terms.append((c, perm))
        for i in range(n):
            R[i][perm[i]] -= c
            if abs(R[i][perm[i]]) < 1e-13:
                R[i][perm[i]] = 0.0
    return terms


def main():
    matrices = [
        [[0.5, 0.5, 0.0], [0.25, 0.25, 0.5], [0.25, 0.25, 0.5]],
        [[1/3, 1/3, 1/3], [1/3, 1/3, 1/3], [1/3, 1/3, 1/3]],
        [[0.4, 0.3, 0.2, 0.1], [0.1, 0.4, 0.3, 0.2], [0.2, 0.1, 0.4, 0.3], [0.3, 0.2, 0.1, 0.4]],
        [[0.5, 0.0, 0.5, 0.0], [0.0, 0.6, 0.0, 0.4], [0.5, 0.0, 0.5, 0.0], [0.0, 0.4, 0.0, 0.6]],
        [[0.2, 0.5, 0.3, 0.0], [0.3, 0.0, 0.2, 0.5], [0.5, 0.2, 0.0, 0.3], [0.0, 0.3, 0.5, 0.2]],
    ]
    decomposed = 0
    total_terms = 0
    for A in matrices:
        n = len(A)
        for i in range(n):
            assert abs(sum(A[i]) - 1.0) < 1e-12
            assert abs(sum(A[r][i] for r in range(n)) - 1.0) < 1e-12
        terms = birkhoff_decompose(A)
        assert abs(sum(c for c, _ in terms) - 1.0) < 1e-11
        # Reconstruct A from convex combination of permutation matrices
        rec = [[0.0] * n for _ in range(n)]
        for c, perm in terms:
            assert c > 0
            for i in range(n):
                rec[i][perm[i]] += c
        for i in range(n):
            for j in range(n):
                assert abs(rec[i][j] - A[i][j]) < 1e-11
        # Verify l_inf contraction on test vectors
        v = [(-1) ** i * (i + 1.5) for i in range(n)]
        M = max(abs(x) for x in v)
        Av = [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]
        assert max(abs(x) for x in Av) <= M + 1e-12
        decomposed += 1
        total_terms += len(terms)
    out = {
        "matrices_decomposed": decomposed,
        "total_perm_terms": total_terms,
        "all_exact_reconstructions": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
