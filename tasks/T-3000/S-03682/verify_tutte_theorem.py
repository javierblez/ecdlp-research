#!/usr/bin/env python3
"""Independent verification of Tutte's 1-Factor (Perfect Matching) Theorem (1947).
Tests both directions (perfect matching existence <=> Tutte's odd-component condition)
across structured graphs (Petersen, prisms, bipartite, K_{1,3}, 16-vertex 3-regular
graph with 3 odd components of size 5, odd cliques) and 80 random graphs."""

import itertools
import json
import random
from collections import deque


def make_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v
        adj[u].add(v)
        adj[v].add(u)
    return adj


def odd_components_after_removing(n, adj, S):
    rem = set(range(n)) - S
    seen = set()
    odds = 0
    for start in rem:
        if start in seen:
            continue
        comp = {start}
        q = deque([start])
        seen.add(start)
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v in rem and v not in seen:
                    seen.add(v)
                    comp.add(v)
                    q.append(v)
        if len(comp) % 2 == 1:
            odds += 1
    return odds


def find_tutte_violator(n, adj):
    """Exact search for a subset S with odd_components(G - S) > |S| (for n <= 12)."""
    for r in range(n + 1):
        for comb in itertools.combinations(range(n), r):
            S = set(comb)
            if odd_components_after_removing(n, adj, S) > len(S):
                return S
    return None


def find_perfect_matching(n, adj):
    """Exact backtracking search for a perfect matching (returns dict involution or None)."""
    if n % 2 == 1:
        return None
    matched = {}

    def dfs(rem):
        if not rem:
            return True
        # Pick vertex with minimum available degree (fail-fast)
        u = min(rem, key=lambda x: sum(1 for v in adj[x] if v in rem))
        rem2 = rem - {u}
        for v in adj[u]:
            if v in rem2:
                matched[u] = v
                matched[v] = u
                if dfs(rem2 - {v}):
                    return True
                del matched[u]
                del matched[v]
        return False

    return matched if dfs(set(range(n))) else None


def verify_matching(n, adj, f):
    assert len(f) == n
    for v in range(n):
        u = f[v]
        assert f[u] == v and u != v and u in adj[v]


def petersen_graph():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    return 10, make_graph(10, edges)


def sylvester_16_3reg():
    """16-vertex 3-regular graph with a cut-vertex 0 whose removal leaves
    three 5-vertex (odd) components -> violates Tutte's condition at S={0} (3 > 1)."""
    edges = []
    nxt = 1
    for _ in range(3):
        a, u1, u2, u3, u4 = nxt, nxt + 1, nxt + 2, nxt + 3, nxt + 4
        nxt += 5
        edges.extend([(0, a), (a, u1), (a, u2), (u1, u3), (u1, u4), (u2, u3), (u2, u4), (u3, u4)])
    return nxt, make_graph(nxt, edges)


def main():
    rng = random.Random(20260418)
    pm_count = 0
    violator_count = 0

    # 1. Petersen graph (10 vertices, 3-regular, bridgeless -> has PM)
    n, adj = petersen_graph()
    pm = find_perfect_matching(n, adj)
    assert pm is not None
    verify_matching(n, adj, pm)
    assert find_tutte_violator(n, adj) is None
    pm_count += 1

    # 2. Sylvester-type 16-vertex 3-regular graph: fails Tutte at S={0} with 3 odd components > 1
    n16, adj16 = sylvester_16_3reg()
    assert odd_components_after_removing(n16, adj16, {0}) == 3 > 1
    assert find_perfect_matching(n16, adj16) is None
    violator_count += 1

    # 3. Claw K_{1,3} and odd clique K_5
    adj_claw = make_graph(4, [(0, 1), (0, 2), (0, 3)])
    assert find_perfect_matching(4, adj_claw) is None
    assert find_tutte_violator(4, adj_claw) == {0}
    violator_count += 1

    adj_k5 = make_graph(5, [(i, j) for i in range(5) for j in range(i + 1, 5)])
    assert find_perfect_matching(5, adj_k5) is None
    assert find_tutte_violator(5, adj_k5) == set()
    violator_count += 1

    # 4. 80 random graphs on n = 4..10 vertices: exact equivalence PM <=> TutteCondition
    for _ in range(80):
        n = rng.choice([4, 6, 7, 8, 10])
        p = rng.uniform(0.18, 0.55)
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
        adj = make_graph(n, edges)
        pm = find_perfect_matching(n, adj)
        viol = find_tutte_violator(n, adj)
        if pm is not None:
            verify_matching(n, adj, pm)
            assert viol is None, "Graph with PM violated Tutte condition!"
            pm_count += 1
        else:
            assert viol is not None, "Graph without PM satisfied Tutte condition!"
            assert odd_components_after_removing(n, adj, viol) > len(viol)
            violator_count += 1

    out = {
        "theorem": "Tutte's 1-Factor Theorem (1947)",
        "graphs_verified": pm_count + violator_count,
        "with_perfect_matching": pm_count,
        "with_tutte_violator": violator_count,
        "petersen_has_pm": True,
        "sylvester_16_3reg_odd_comps_at_cut": 3,
        "all_checks_pass": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
