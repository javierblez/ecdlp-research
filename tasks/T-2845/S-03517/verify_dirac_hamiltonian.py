#!/usr/bin/env python3
"""Pure-Python stdlib verifier for DiracHamiltonian.lean (1952)."""
import json
import random


def find_hamiltonian_cycle(n, adj):
    """Exact Dirac constructive algorithm (longest path + crossover flip + bridge extension)."""
    # Start with a maximal simple path
    path = [0]
    in_path = {0}
    while True:
        extended = False
        for w in adj[path[-1]]:
            if w not in in_path:
                path.append(w)
                in_path.add(w)
                extended = True
                break
        if extended:
            continue
        for w in adj[path[0]]:
            if w not in in_path:
                path.insert(0, w)
                in_path.add(w)
                extended = True
                break
        if extended:
            continue
        # Close path into a cycle via Dirac crossover
        if path[0] in adj[path[-1]]:
            cyc = path[:]
        else:
            cyc = None
            for i in range(len(path) - 1):
                if path[i + 1] in adj[path[0]] and path[-1] in adj[path[i]]:
                    cyc = path[: i + 1] + list(reversed(path[i + 1 :]))
                    break
            assert cyc is not None
        if len(cyc) == n:
            return cyc
        # Find bridge vertex outside cyc adjacent to cyc
        cyc_set = set(cyc)
        bridge = None
        for idx, v in enumerate(cyc):
            for w in adj[v]:
                if w not in cyc_set:
                    bridge = (w, idx)
                    break
            if bridge is not None:
                break
        assert bridge is not None
        w, idx = bridge
        path = [w] + cyc[idx:] + cyc[:idx]
        in_path = set(path)


def verify():
    rng = random.Random(19520401)
    trials = 30
    dirac_graphs_tested = 0
    diam_le_2_ok = 0
    ham_cycle_ok = 0

    for _ in range(trials):
        n = rng.randint(6, 18)
        min_deg = (n + 1) // 2
        # Build random graph satisfying Dirac condition 2*deg(v) >= n
        adj = [set() for _ in range(n)]
        # Start with circulant regular graph of degree >= min_deg
        for v in range(n):
            for d in range(1, (min_deg + 1) // 2 + 1):
                u = (v + d) % n
                if u != v:
                    adj[v].add(u)
                    adj[u].add(v)
        # Ensure every vertex has 2*deg >= n
        while any(2 * len(adj[v]) < n for v in range(n)):
            v = min(range(n), key=lambda x: len(adj[x]))
            cands = [u for u in range(n) if u != v and u not in adj[v]]
            u = rng.choice(cands)
            adj[v].add(u)
            adj[u].add(v)
        # Add some random extra edges
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.2:
                    adj[u].add(v)
                    adj[v].add(u)
        assert all(2 * len(adj[v]) >= n for v in range(n))
        dirac_graphs_tested += 1

        # Verify diameter <= 2
        d2 = True
        for u in range(n):
            for v in range(u + 1, n):
                if v not in adj[u] and not (adj[u] & adj[v]):
                    d2 = False
        if d2:
            diam_le_2_ok += 1

        cyc = find_hamiltonian_cycle(n, adj)
        valid = (
            len(cyc) == n
            and len(set(cyc)) == n
            and all(cyc[(i + 1) % n] in adj[cyc[i]] for i in range(n))
        )
        if valid:
            ham_cycle_ok += 1

    out = {
        "dirac_graphs_tested": dirac_graphs_tested,
        "diam_le_2_ok": diam_le_2_ok,
        "ham_cycle_ok": ham_cycle_ok,
        "all_checks_pass": (
            dirac_graphs_tested == trials
            and diam_le_2_ok == trials
            and ham_cycle_ok == trials
        ),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
