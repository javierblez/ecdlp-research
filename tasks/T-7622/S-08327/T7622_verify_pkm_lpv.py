#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier/model probe for T-7622.

Validates: (1) graph cycle-rank and BFS spanning-forest fundamental-cycle
extraction on synthetic graphs, including a long-cycle caveat; (2) generic
heuristic model arithmetic with symbolic bit parameters; (3) toy synthetic
small-prime-field curve checks for smooth p-1/p+1 factor bases and k=2 graph
elimination over the toy curve group.  All model numbers are heuristic and no
named-curve parameters or attack claims are used.
"""
import json
import math
import random
from collections import deque


# ---------------------------------------------------------------------------
# Graph / BFS spanning-forest extraction
# ---------------------------------------------------------------------------


def make_random_graph(V, d, seed):
    rng = random.Random(seed)
    target = max(V, int(d * V / 2.0))
    edges = set()
    while len(edges) < target:
        u = rng.randrange(V)
        v = rng.randrange(V)
        if u == v:
            continue
        if u > v:
            u, v = v, u
        edges.add((u, v))
    return sorted(edges)


def bfs_spanning_forest(V, edges):
    adj = [[] for _ in range(V)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    depth = [-1] * V
    parent = [-1] * V
    components = 0
    max_depth = 0
    for root in range(V):
        if depth[root] >= 0:
            continue
        components += 1
        depth[root] = 0
        q = deque([root])
        while q:
            u = q.popleft()
            if depth[u] > max_depth:
                max_depth = depth[u]
            for w in adj[u]:
                if depth[w] < 0:
                    depth[w] = depth[u] + 1
                    parent[w] = u
                    q.append(w)
    tree = set()
    for v in range(V):
        if parent[v] >= 0:
            a, b = v, parent[v]
            if a > b:
                a, b = b, a
            tree.add((a, b))
    extra = [e for e in edges if e not in tree]
    lengths = []
    for u, v in extra:
        a, b = u, v
        length = 0
        while depth[a] > depth[b]:
            a = parent[a]
            length += 1
        while depth[b] > depth[a]:
            b = parent[b]
            length += 1
        while a != b:
            a = parent[a]
            b = parent[b]
            length += 2
        lengths.append(length + 1)
    return components, max_depth, len(tree), len(extra), lengths, tree


def graph_checks():
    cases = [(200, 2.0, 11), (500, 2.5, 12), (1000, 1.8, 13)]
    violations = 0
    total_extra = 0
    total_cycle_length = 0
    for V, d, seed in cases:
        edges = make_random_graph(V, d, seed)
        E = len(edges)
        comp, max_depth, tree_n, extra_n, lengths, _ = bfs_spanning_forest(V, edges)
        beta = E - V + comp
        if tree_n != V - comp or extra_n != beta or len(lengths) != extra_n:
            violations += 1
        if max_depth > V:
            violations += 1
        total_extra += extra_n
        total_cycle_length += sum(lengths)
    # Adversarial long-cycle graph: path 0-1-...-(V-1) plus chord {0,V-1}.
    V = 500
    path_edges = [(i, i + 1) for i in range(V - 1)] + [(0, V - 1)]
    comp, max_depth, tree_n, extra_n, lengths, _ = bfs_spanning_forest(V, path_edges)
    if not (len(path_edges) == V and comp == 1 and extra_n == 1 and lengths == [V]):
        violations += 1
    return {
        "graph_cases": len(cases),
        "graph_violations": violations,
        "graph_total_fundamental_cycles": total_extra,
        "graph_mean_cycle_length_scaled": round(total_cycle_length / total_extra, 4) if total_extra else 0,
        "adversarial_long_cycle_length": lengths[0] if lengths else 0,
        "adversarial_graph_vertices": V,
    }


# ---------------------------------------------------------------------------
# Generic heuristic model arithmetic (no named curves)
# ---------------------------------------------------------------------------


def cycle_weight_w(d, bbits):
    """Solve d^w = 2 w B by fixed-point iteration, with B = 2^bbits."""
    B = 2.0 ** bbits
    ln_d = math.log(d)
    w = max(2.0, math.log(2.0 * B) / ln_d)
    for _ in range(50):
        nxt = (math.log(2.0 * B) + math.log(max(w, 1.0))) / ln_d
        if abs(nxt - w) < 1e-12:
            w = nxt
            break
        w = nxt
    return max(2.0, w)


def model_arithmetic_scenarios():
    # Abstract parameter tuples: (P_bits, r_bits, b_bits, l_bits, m, d)
    scenarios = [
        (256, 256, 42, 86, 4, 2.0),
        (384, 384, 64, 132, 4, 2.0),
        (512, 512, 100, 200, 4, 2.5),
    ]
    totals = []
    storage_bits = []
    baseline_bits = []
    for P, rbits, b, l, m, d in scenarios:
        V = 2.0 ** (l - 1) if l >= 1 else 1.0
        B = 2.0 ** b
        L = 2.0 ** l
        K = B + L / 4.0
        logK = math.log2(max(K, 1.0))
        q_log = (m - 2) * b + 2.0 * l - P
        relation = max(logK, logK - q_log)
        w = cycle_weight_w(d, b)
        W = max(1.0, 2.0 * w)
        la = 2.0 * b + math.log2(W)
        total = max(relation, la)
        totals.append(total)
        # endpoint storage: K edges, two generic field elements of P bits each.
        storage_bits.append(logK + math.log2(max(P, 1) * 8.0 / 8.0 * 2.0))
        baseline_bits.append(rbits / 2.0)
    return {
        "model_scenarios": len(scenarios),
        "model_min_total_bits_ceil": int(math.ceil(min(totals))),
        "model_max_total_bits_ceil": int(math.ceil(max(totals))),
        "model_max_storage_bytes_bits_ceil": int(math.ceil(max(storage_bits))),
        "model_sqrt_baseline_min_bits_ceil": int(math.ceil(min(baseline_bits))),
        "model_below_sqrt_in_all_scenarios": all(
            t < base for t, base in zip(totals, baseline_bits)
        ),
    }


# ---------------------------------------------------------------------------
# Synthetic small prime-field curve toy validation
# ---------------------------------------------------------------------------


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return n == d
        d += 1
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, bb * bb % p, t * bb * bb % p, r * bb % p
    return r


def primitive_root(p):
    fac = []
    n = p - 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fac.append(n)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    raise RuntimeError("no primitive root")


def subgroup_xs(p, d):
    g = primitive_root(p)
    h = pow(g, (p - 1) // d, p)
    return sorted({pow(h, k, p) for k in range(d)})


def sparse_eliminate_large(rows, r):
    pivots = {}
    relations = []
    for large, small, const in rows:
        L = {v: c % r for v, c in large.items() if c % r}
        S = [c % r for c in small]
        C = const % r
        while L:
            v = min(L)
            if v not in pivots:
                inv = pow(L[v], -1, r)
                L = {w: (c * inv) % r for w, c in L.items() if (c * inv) % r}
                S = [(c * inv) % r for c in S]
                C = (C * inv) % r
                pivots[v] = (L, S, C)
                break
            pL, pS, pC = pivots[v]
            factor = L[v]
            for w, c in pL.items():
                val = (L.get(w, 0) - factor * c) % r
                if val:
                    L[w] = val
                elif w in L:
                    del L[w]
            S = [(a - factor * b) % r for a, b in zip(S, pS)]
            C = (C - factor * pC) % r
        else:
            if any(S):
                relations.append((S, C))
    return relations


def solve_linear_fp(relations, num_vars, r):
    mat = [S[:] + [C % r] for S, C in relations]
    pivots = []
    row = 0
    for col in range(num_vars):
        pivot_row = None
        for i in range(row, len(mat)):
            if mat[i][col] % r:
                pivot_row = i
                break
        if pivot_row is None:
            continue
        mat[row], mat[pivot_row] = mat[pivot_row], mat[row]
        inv = pow(mat[row][col], -1, r)
        mat[row] = [(c * inv) % r for c in mat[row]]
        for i in range(len(mat)):
            if i != row and mat[i][col] % r:
                factor = mat[i][col]
                mat[i] = [(a - factor * b) % r for a, b in zip(mat[i], mat[row])]
        pivots.append(col)
        row += 1
        if row == num_vars:
            break
    if len(pivots) != num_vars:
        return None
    sol = [0] * num_vars
    for i, col in enumerate(pivots):
        sol[col] = mat[i][-1] % r
    return sol


def toy_curve_validation():
    violations = 0
    # Synthetic prime-order curve over F_257 with smooth p-1=2^8.
    p, a, b = 257, 1, 7
    r = 1 + sum(1 + legendre((x * x * x + a * x + b) % p, p) for x in range(p))
    if not (is_prime(p) and is_prime(r) and r == 281 and p - 1 == 256):
        violations += 1
    # Generator/log table over the toy curve group.
    G = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs and legendre(rhs, p) == 1:
            G = (x, sqrt_mod(rhs, p))
            break
    if G is None or ec_mul(r, G, p, a) is not None:
        violations += 1
    log_map = {}
    cur = None
    for k in range(r):
        log_map[cur] = k
        cur = ec_add(cur, G, p, a)
    if cur is not None or len(log_map) != r:
        violations += 1

    def curve_points_from_xs(xs):
        out = []
        for x in xs:
            rhs = (x * x * x + a * x + b) % p
            if rhs and legendre(rhs, p) == 1:
                y = sqrt_mod(rhs, p)
                out.append(((x, y), log_map[(x, y)]))
        return out

    small = curve_points_from_xs(subgroup_xs(p, 16))
    large = curve_points_from_xs(subgroup_xs(p, 64))
    small_logs = [k for _, k in small]
    large_logs = [k for _, k in large]
    if len(small) == 0 or len(large) == 0:
        violations += 1

    # Toy k=2 graph-cycle elimination over the synthetic curve group.
    V = len(large)
    Bn = len(small)
    rng = random.Random(7622)
    target_w = 73
    edges = []
    for _ in range(max(3 * V, 12)):
        u = rng.randrange(V)
        v = rng.randrange(V)
        if u != v:
            edges.append((u, v))
    rows = []
    for idx, (u, v) in enumerate(edges):
        i = rng.randrange(Bn)
        j = rng.randrange(Bn)
        si = 1 if rng.randrange(2) == 0 else -1
        sj = 1 if rng.randrange(2) == 0 else -1
        vcoeff = 1 + (idx % 2)
        small_part = (si * small_logs[i] + sj * small_logs[j]) % r
        large_part = (large_logs[u] + large_logs[v]) % r
        rhs = (small_part + large_part - vcoeff * target_w) % r
        S = [0] * (Bn + 1)
        S[i] = (S[i] + si) % r
        S[j] = (S[j] + sj) % r
        S[Bn] = (-vcoeff) % r
        L = {}
        L[u] = (L.get(u, 0) + 1) % r
        L[v] = (L.get(v, 0) + 1) % r
        L = {w: c for w, c in L.items() if c % r}
        rows.append((L, S, rhs))
    relations = sparse_eliminate_large(rows, r)
    true_solution = [k % r for k in small_logs] + [target_w % r]
    sol = solve_linear_fp(relations, Bn + 1, r)
    if sol != true_solution:
        violations += 1
    if len(relations) < Bn + 1:
        violations += 1

    # Synthetic p+1 norm-1 torus trace validation over F_127 (127+1=2^7).
    pt, at, bt = 127, 1, 7
    rt = 1 + sum(1 + legendre((x * x * x + at * x + bt) % pt, pt)
                 for x in range(pt))
    if not (is_prime(pt) and is_prime(rt) and pt + 1 == 128):
        violations += 1

    def mul2(A, Bb):
        return ((A[0] * Bb[0] - A[1] * Bb[1]) % pt,
                (A[0] * Bb[1] + A[1] * Bb[0]) % pt)

    def pow2(A, e):
        R = (1, 0)
        while e:
            if e & 1:
                R = mul2(R, A)
            A = mul2(A, A)
            e >>= 1
        return R

    norm1 = [(u, v) for u in range(pt) for v in range(pt)
             if (u * u + v * v) % pt == 1]
    gen = None
    for A in norm1:
        if pow2(A, 128) == (1, 0) and pow2(A, 64) != (1, 0):
            gen = A
            break
    if gen is None:
        violations += 1

    def dickson(n, x):
        if n == 0:
            return 2 % pt
        if n == 1:
            return x % pt
        d0, d1 = 2 % pt, x % pt
        for _ in range(2, n + 1):
            d0, d1 = d1, (x * d1 - d0) % pt
        return d1

    torus_checks = 0
    torus_count_ok = 0
    for d in (16, 64):
        h = pow2(gen, 128 // d)
        xs = set()
        cur2 = (1, 0)
        for _ in range(d):
            xs.add((2 * cur2[0]) % pt)
            cur2 = mul2(cur2, h)
        torus_checks += 1
        if len(xs) == d // 2 + 1 and all(dickson(d, x) == 2 for x in xs):
            torus_count_ok += 1
        # Also check D_d(x)=2 roots in F_p have exactly d/2+1 solutions.
        roots = [x for x in range(pt) if dickson(d, x) == 2]
        if len(roots) != d // 2 + 1:
            violations += 1
        # Valid curve x values in trace image.
        fb = sum(1 for x in xs
                 if (x * x * x + at * x + bt) % pt != 0
                 and legendre((x * x * x + at * x + bt) % pt, pt) == 1)
        if fb <= 0:
            violations += 1

    return {
        "toy_curve_p": p,
        "toy_curve_order_r": r,
        "toy_p_minus_1": p - 1,
        "toy_small_fb_points": Bn,
        "toy_large_fb_points": V,
        "toy_graph_edges": len(edges),
        "toy_elimination_relations": len(relations),
        "toy_small_logs_and_target_recovered": sol == true_solution,
        "torus_curve_p": pt,
        "torus_curve_order_r": rt,
        "torus_trace_checks": torus_checks,
        "torus_trace_count_and_dickson_ok": torus_count_ok,
        "violations": violations,
    }


def main():
    g = graph_checks()
    m = model_arithmetic_scenarios()
    t = toy_curve_validation()
    violations = g["graph_violations"] + t["violations"] + (0 if m["model_scenarios"] == 3 else 1)
    out = {
        "ok": violations == 0,
        "violations": violations,
        **{k: v for k, v in g.items() if k != "graph_violations"},
        **m,
        **{k: v for k, v in t.items() if k != "violations"},
        "toy_curve_violations": t["violations"],
        "model_label_heuristic_no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
