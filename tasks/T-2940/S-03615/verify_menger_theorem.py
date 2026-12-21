#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for Menger's Edge- & Vertex-Disjoint s-t Paths Theorems."""
import collections
import hashlib
import json
import pathlib
import random
import sys


def max_edge_disjoint_and_cut(n: int, arcs: list[tuple[int, int]], s: int, t: int):
    arc_set = set(arcs)
    flow = set()

    def find_aug():
        parent = {s: None}
        q = collections.deque([s])
        while q:
            u = q.popleft()
            if u == t:
                path = []
                cur = t
                while cur is not None:
                    path.append(cur)
                    cur = parent[cur]
                return list(reversed(path))
            for a, b in arc_set:
                if a == u and (a, b) not in flow and b not in parent:
                    parent[b] = u
                    q.append(b)
            for a, b in flow:
                if b == u and a not in parent:
                    parent[a] = u
                    q.append(a)
        return None

    while True:
        p = find_aug()
        if p is None:
            break
        for i in range(len(p) - 1):
            u, v = p[i], p[i + 1]
            if (u, v) in arc_set and (u, v) not in flow:
                flow.add((u, v))
            else:
                assert (v, u) in flow
                flow.remove((v, u))

    # Extract residual reachable set S and min edge cut C
    S = {s}
    q = collections.deque([s])
    while q:
        u = q.popleft()
        for a, b in arc_set:
            if a == u and (a, b) not in flow and b not in S:
                S.add(b)
                q.append(b)
        for a, b in flow:
            if b == u and a not in S:
                S.add(a)
                q.append(a)
    assert t not in S
    cut = [(a, b) for (a, b) in arc_set if a in S and b not in S]

    # Decompose flow into k pairwise edge-disjoint simple s-t paths
    rem = set(flow)
    paths = []
    while True:
        parent = {s: None}
        q = collections.deque([s])
        while q and t not in parent:
            u = q.popleft()
            for a, b in rem:
                if a == u and b not in parent:
                    parent[b] = u
                    q.append(b)
        if t not in parent:
            break
        p = []
        cur = t
        while cur is not None:
            p.append(cur)
            cur = parent[cur]
        p.reverse()
        for i in range(len(p) - 1):
            rem.remove((p[i], p[i + 1]))
        paths.append(p)

    # Verify cut separates s from t in arc_set \ cut
    cut_set = set(cut)
    vis = {s}
    q = collections.deque([s])
    while q:
        u = q.popleft()
        for a, b in arc_set:
            if a == u and (a, b) not in cut_set and b not in vis:
                vis.add(b)
                q.append(b)
    assert t not in vis
    assert len(paths) == len(cut)
    return paths, cut


def verify_vertex_menger(n: int, arcs: list[tuple[int, int]], s: int, t: int):
    arcs = [(u, v) for (u, v) in set(arcs) if u != v and not (u == s and v == t)]
    # Split v -> (2*v = in, 2*v+1 = out)
    split_arcs = []
    for v in range(n):
        if v != s and v != t:
            split_arcs.append((2 * v, 2 * v + 1))
    for u, v in arcs:
        split_arcs.append((2 * u + 1, 2 * v))
    sp_paths, sp_cut = max_edge_disjoint_and_cut(2 * n, split_arcs, 2 * s + 1, 2 * t)
    # Project paths and cut
    vpaths = []
    for sp in sp_paths:
        vp = [s] + [sp[i] // 2 for i in range(1, len(sp) - 1, 2)] + [t]
        assert len(vp) == len(set(vp))
        vpaths.append(vp)
    # Check internal vertex disjointness
    used = set()
    for vp in vpaths:
        for v in vp[1:-1]:
            assert v not in used
            used.add(v)
    sep = set()
    for a, b in sp_cut:
        va, vb = a // 2, b // 2
        if va != s and va != t:
            sep.add(va)
        elif vb != s and vb != t:
            sep.add(vb)
    assert s not in sep and t not in sep and len(sep) == len(vpaths)
    # Verify sep disconnects s from t
    vis = {s}
    q = collections.deque([s])
    while q:
        u = q.popleft()
        for a, b in arcs:
            if a == u and b not in sep and b not in vis:
                vis.add(b)
                q.append(b)
    assert t not in vis
    return len(vpaths)


def main():
    here = pathlib.Path(__file__).resolve().parent
    lean_file = here / "MengerTheorem.lean"
    lean_sha256 = hashlib.sha256(lean_file.read_text(encoding="utf-8").encode("utf-8")).hexdigest()

    rng = random.Random(1927)
    edge_sum_k = 0
    vert_sum_k = 0
    trials = 40
    for _ in range(trials):
        n = rng.randint(6, 14)
        p = rng.uniform(0.25, 0.55)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < p]
        ep, ec = max_edge_disjoint_and_cut(n, arcs, 0, n - 1)
        assert len(ep) == len(ec)
        edge_sum_k += len(ep)
        vk = verify_vertex_menger(n, arcs, 0, n - 1)
        vert_sum_k += vk

    out = {
        "all_checks_pass": True,
        "edge_menger_sum_k": edge_sum_k,
        "lean_file": "MengerTheorem.lean",
        "lean_sha256": lean_sha256,
        "random_digraphs_tested": trials,
        "vertex_menger_sum_k": vert_sum_k,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    sys.exit(main())
