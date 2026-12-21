#!/usr/bin/env python3
"""Pure-Python stdlib verifier for FloydWarshall.lean (1962)."""
import json
import random

INF = 10**18


def floyd_warshall(n, edges):
    dist = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for u, v, w in edges:
        if w < dist[u][v]:
            dist[u][v] = w
    for k in range(n):
        for i in range(n):
            dik = dist[i][k]
            if dik >= INF:
                continue
            row_k = dist[k]
            row_i = dist[i]
            for j in range(n):
                cand = dik + row_k[j]
                if cand < row_i[j]:
                    row_i[j] = cand
    return dist


def dijkstra_all_pairs(n, edges):
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        adj[u].append((v, w))
    out = []
    for s in range(n):
        d = [INF] * n
        d[s] = 0
        used = [False] * n
        for _ in range(n):
            u = -1
            best = INF
            for v in range(n):
                if not used[v] and d[v] < best:
                    best = d[v]
                    u = v
            if u == -1:
                break
            used[u] = True
            for v, w in adj[u]:
                if d[u] + w < d[v]:
                    d[v] = d[u] + w
        out.append(d)
    return out


def verify():
    rng = random.Random(19620601)
    trials = 25
    exact_match = 0
    tri_ok = 0
    idem_ok = 0
    diag_ok = 0

    for _ in range(trials):
        n = rng.randint(4, 10)
        edges = []
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    edges.append((u, v, rng.randint(0, 20)))
        fw = floyd_warshall(n, edges)
        dj = dijkstra_all_pairs(n, edges)
        if fw == dj:
            exact_match += 1
        if all(fw[i][i] == 0 for i in range(n)):
            diag_ok += 1
        if all(fw[i][j] <= fw[i][m] + fw[m][j] for i in range(n) for m in range(n) for j in range(n)):
            tri_ok += 1
        sq = [[min(fw[i][m] + fw[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
        if sq == fw:
            idem_ok += 1

    out = {
        "trials": trials,
        "fw_equals_all_pairs_dijkstra": exact_match,
        "zero_diagonal_ok": diag_ok,
        "triangle_inequality_ok": tri_ok,
        "min_plus_idempotent_ok": idem_ok,
        "all_checks_pass": (
            exact_match == trials
            and diag_ok == trials
            and tri_ok == trials
            and idem_ok == trials
        ),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
