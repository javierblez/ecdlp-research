#!/usr/bin/env python3
"""Independent verification of the Lovasz Local Lemma (1975) and Moser-Tardos
resampling algorithm on k-SAT instances and k-uniform hypergraph 2-coloring instances
satisfying the symmetric LLL condition e * p * (d + 1) <= 1."""

import json
import math
import random


def moser_tardos_ksat(m, clauses, rng, max_resamples=50000):
    """clauses: list of dicts {var_idx: forbidden_bool}. Satisfied iff some v has assign[v] != forbidden."""
    assign = [rng.choice([False, True]) for _ in range(m)]
    resamples = 0
    while resamples < max_resamples:
        bad_idx = None
        for idx, cl in enumerate(clauses):
            if all(assign[v] == forb for v, forb in cl.items()):
                bad_idx = idx
                break
        if bad_idx is None:
            return assign, resamples
        for v in clauses[bad_idx]:
            assign[v] = rng.choice([False, True])
        resamples += 1
    raise AssertionError("Moser-Tardos did not converge on LLL-regime k-SAT instance!")


def moser_tardos_hypergraph(m, edges, rng, max_resamples=50000):
    """edges: list of sets of vertex indices. Properly 2-colored iff no edge is monochromatic."""
    col = [rng.choice([False, True]) for _ in range(m)]
    resamples = 0
    while resamples < max_resamples:
        bad_idx = None
        for idx, e in enumerate(edges):
            vals = {col[v] for v in e}
            if len(vals) == 1:
                bad_idx = idx
                break
        if bad_idx is None:
            return col, resamples
        for v in edges[bad_idx]:
            col[v] = rng.choice([False, True])
        resamples += 1
    raise AssertionError("Moser-Tardos did not converge on LLL-regime hypergraph!")


def max_dep_degree(sets):
    n = len(sets)
    best = 0
    for i in range(n):
        deg = sum(1 for j in range(n) if j != i and (sets[i] & sets[j]))
        if deg > best:
            best = deg
    return best


def main():
    rng = random.Random(20260420)
    e = math.e

    # 1. Verify exponential inequality (1 - 1/(d+1))^d >= 1/e for d = 1..200
    for d in range(1, 201):
        lhs = (1.0 - 1.0 / (d + 1)) ** d
        assert lhs >= 1.0 / e - 1e-15

    # 2. 25 k-SAT instances (k = 5, 6, 7) strictly inside the symmetric LLL regime e*(d+1) <= 2^k
    ksat_verified = 0
    total_ksat_resamples = 0
    for trial in range(25):
        k = 5 + (trial % 3)  # k in {5, 6, 7}, 2^k in {32, 64, 128}
        max_d = int((2 ** k) / e) - 1
        # Build a cyclic overlapping k-CNF where each variable appears in at most 2 clauses -> d <= 2*k <= max_d
        n_clauses = 40
        stride = max(1, k // 2)
        m = n_clauses * stride + k
        clauses = []
        var_sets = []
        for i in range(n_clauses):
            vs = [(i * stride + t) % m for t in range(k)]
            assert len(set(vs)) == k
            var_sets.append(set(vs))
            clauses.append({v: rng.choice([False, True]) for v in vs})
        d = max_dep_degree(var_sets)
        assert e * (d + 1) <= 2 ** k, f"d={d} exceeds LLL threshold for k={k}"
        assign, res = moser_tardos_ksat(m, clauses, rng)
        for cl in clauses:
            assert any(assign[v] != forb for v, forb in cl.items())
        ksat_verified += 1
        total_ksat_resamples += res

    # 3. 25 k-uniform hypergraphs (k = 6, 7, 8) inside symmetric LLL regime e*(d+1) <= 2^(k-1)
    hyp_verified = 0
    total_hyp_resamples = 0
    for trial in range(25):
        k = 6 + (trial % 3)  # 2^(k-1) in {32, 64, 128}
        n_edges = 40
        stride = max(1, k // 2)
        m = n_edges * stride + k
        edges = [set((i * stride + t) % m for t in range(k)) for i in range(n_edges)]
        assert all(len(ed) == k for ed in edges)
        d = max_dep_degree(edges)
        assert e * (d + 1) <= 2 ** (k - 1)
        col, res = moser_tardos_hypergraph(m, edges, rng)
        for ed in edges:
            assert any(col[v] for v in ed) and any(not col[v] for v in ed)
        hyp_verified += 1
        total_hyp_resamples += res

    out = {
        "theorem": "Lovasz Local Lemma (1975)",
        "exp_bound_checked_up_to_d": 200,
        "ksat_instances_verified": ksat_verified,
        "total_ksat_resamples": total_ksat_resamples,
        "hypergraph_instances_verified": hyp_verified,
        "total_hypergraph_resamples": total_hyp_resamples,
        "all_checks_pass": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
