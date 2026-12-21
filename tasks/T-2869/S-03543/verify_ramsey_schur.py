#!/usr/bin/env python3
"""Pure-Python stdlib verifier for RamseySchur.lean."""
import json
import math
import random


def has_mono_clique(n, adj_col, color, k):
    """Exact backtracking search for a monochromatic k-clique of given color."""
    verts = list(range(n))

    def bt(start, chosen):
        if len(chosen) == k:
            return True
        if len(chosen) + (n - start) < k:
            return False
        for v in range(start, n):
            if all(adj_col[u][v] == color for u in chosen):
                chosen.append(v)
                if bt(v + 1, chosen):
                    return True
                chosen.pop()
        return False

    return bt(0, [])


def has_schur_triple(N, chi):
    for a in range(1, N):
        for b in range(a, N - a):
            if chi[a] == chi[b] == chi[a + b]:
                return True
    return False


def verify():
    rng = random.Random(19301916)

    # 1. Verify Erdos-Szekeres bound R(3,3) <= C(4,2) = 6 and R(3,4) <= C(5,2) = 10
    es_33_ok = 0
    for _ in range(30):
        n = math.comb(3 + 3 - 2, 3 - 1)  # 6
        col = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                c = rng.randint(0, 1)
                col[i][j] = col[j][i] = c
        if has_mono_clique(n, col, 0, 3) or has_mono_clique(n, col, 1, 3):
            es_33_ok += 1

    es_34_ok = 0
    for _ in range(25):
        n = math.comb(3 + 4 - 2, 3 - 1)  # 10
        col = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                c = rng.randint(0, 1)
                col[i][j] = col[j][i] = c
        if has_mono_clique(n, col, 0, 3) or has_mono_clique(n, col, 1, 4):
            es_34_ok += 1

    # 2. Verify Schur's Theorem for k=2 (S(2)=4, so N=6 forces triple) and k=3 (S(3)=13, so N=15 forces triple)
    schur_k2_ok = 0
    for mask in range(1 << 5):
        chi = [0] + [(mask >> i) & 1 for i in range(5)]
        if has_schur_triple(6, chi):
            schur_k2_ok += 1

    schur_k3_ok = 0
    for _ in range(60):
        chi = [0] + [rng.randint(0, 2) for _ in range(14)]
        if has_schur_triple(15, chi):
            schur_k3_ok += 1

    out = {
        "es_33_ok": es_33_ok,
        "es_34_ok": es_34_ok,
        "schur_k2_exhaustive_ok": schur_k2_ok,
        "schur_k3_random_ok": schur_k3_ok,
        "all_checks_pass": (
            es_33_ok == 30
            and es_34_ok == 25
            and schur_k2_ok == 32
            and schur_k3_ok == 60
        ),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
