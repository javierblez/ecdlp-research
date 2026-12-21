#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for Konig's Line Coloring Theorem (chi'(G) = Delta(G))."""
import hashlib
import json
import pathlib
import random
import sys


def konig_edge_color(n_left: int, n_right: int, edges: list[tuple[int, int]]) -> tuple[int, dict]:
    left_deg = [0] * n_left
    right_deg = [0] * n_right
    for u, v in edges:
        left_deg[u] += 1
        right_deg[v] += 1
    delta = max(max(left_deg, default=0), max(right_deg, default=0))
    col = {}
    left_used = [{} for _ in range(n_left)]
    right_used = [{} for _ in range(n_right)]

    for u, v in edges:
        alpha = next(c for c in range(delta) if c not in left_used[u])
        beta = next(c for c in range(delta) if c not in right_used[v])
        if alpha != beta:
            # Trace alternating (beta, alpha) Kempe path from left vertex u
            path = []
            cur_side = 0  # 0 = left, 1 = right
            cur_v = u
            want = beta
            while True:
                if cur_side == 0:
                    if want not in left_used[cur_v]:
                        break
                    nxt = left_used[cur_v][want]
                    path.append((cur_v, nxt, want))
                    cur_v = nxt
                    cur_side = 1
                    want = alpha if want == beta else beta
                else:
                    if want not in right_used[cur_v]:
                        break
                    nxt = right_used[cur_v][want]
                    path.append((nxt, cur_v, want))
                    cur_v = nxt
                    cur_side = 0
                    want = alpha if want == beta else beta
            # Verify Kempe separation: path NEVER reaches right vertex v!
            assert not (cur_side == 1 and cur_v == v)
            # Clear old entries along path, then write swapped colors
            for x, y, c in path:
                del left_used[x][c]
                del right_used[y][c]
            for x, y, c in path:
                nc = alpha if c == beta else beta
                col[(x, y)] = nc
                left_used[x][nc] = y
                right_used[y][nc] = x
        col[(u, v)] = beta
        left_used[u][beta] = v
        right_used[v][beta] = u

    # Verify proper Delta-edge-coloring
    assert len(col) == len(edges)
    seen_l = [set() for _ in range(n_left)]
    seen_r = [set() for _ in range(n_right)]
    for (u, v), c in col.items():
        assert 0 <= c < delta
        assert c not in seen_l[u] and c not in seen_r[v]
        seen_l[u].add(c)
        seen_r[v].add(c)
    return delta, col


def main():
    here = pathlib.Path(__file__).resolve().parent
    lean_file = here / "KonigLineColoring.lean"
    lean_sha256 = hashlib.sha256(lean_file.read_text(encoding="utf-8").encode("utf-8")).hexdigest()

    rng = random.Random(1916)
    graphs_tested = 0
    total_edges_colored = 0
    max_delta_seen = 0

    # Test complete bipartite graphs K_{a, b} + 50 random bipartite graphs
    cases = [(a, b, [(u, v) for u in range(a) for v in range(b)]) for a in range(1, 7) for b in range(1, 7)]
    for _ in range(50):
        nl = rng.randint(4, 14)
        nr = rng.randint(4, 14)
        p = rng.uniform(0.25, 0.75)
        es = [(u, v) for u in range(nl) for v in range(nr) if rng.random() < p]
        cases.append((nl, nr, es))

    for nl, nr, es in cases:
        delta, _ = konig_edge_color(nl, nr, es)
        graphs_tested += 1
        total_edges_colored += len(es)
        if delta > max_delta_seen:
            max_delta_seen = delta

    out = {
        "all_checks_pass": True,
        "graphs_tested": graphs_tested,
        "lean_file": "KonigLineColoring.lean",
        "lean_sha256": lean_sha256,
        "max_delta_verified": max_delta_seen,
        "total_edges_colored": total_edges_colored,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    sys.exit(main())
