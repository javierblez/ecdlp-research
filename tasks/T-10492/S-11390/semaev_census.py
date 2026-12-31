#!/usr/bin/env python3
"""
T-10492: Semaev S_m hypergraph pruning census for m=4..6 on certified prime-order curves.
Uses pre-certified curves for speed with optimized bounds.
"""

import json
import math
import time
from collections import defaultdict, deque
from typing import List, Tuple, Dict, Set, Optional

# Pre-certified curves from our search
CERTIFIED_CURVES = [
    (10007, 28, 9851),
    (15013, 35, 15073),
    (20011, 36, 19927),
    (25013, 9, 24793),
    (30011, 15, 29833),
    (35023, 3, 34763),
]

A = 1  # curve: y^2 = x^3 + x + b
SEED = 20261230
MAX_RELATIONS_M4 = 10000
MAX_RELATIONS_M5 = 5000
MAX_RELATIONS_M6 = 2000


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod_p(a: int, p: int) -> Optional[int]:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def precompute_rhs(p: int) -> List[int]:
    rhs = [0] * p
    for x in range(p):
        rhs[x] = (x * x % p * x + x) % p
    return rhs


def curve_order_from_rhs(rhs_base: List[int], p: int, b: int) -> int:
    count = 1
    half = (p - 1) // 2
    for x in range(p):
        rhs = (rhs_base[x] + b) % p
        if rhs == 0:
            count += 1
        elif pow(rhs, half, p) == 1:
            count += 2
    return count


def ec_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], a: int, b: int, p: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mult(k: int, P: Optional[Tuple[int, int]], a: int, b: int, p: int) -> Optional[Tuple[int, int]]:
    if k == 0 or P is None:
        return None
    if k < 0:
        return scalar_mult(-k, ec_neg(P, p), a, b, p)
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = ec_add(result, addend, a, b, p)
        addend = ec_add(addend, addend, a, b, p)
        k >>= 1
    return result


def ec_neg(P: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def get_factor_base_from_rhs(rhs_base: List[int], p: int, b: int, bound: int) -> List[int]:
    xs = []
    for x in range(bound):
        rhs = (rhs_base[x] + b) % p
        if sqrt_mod_p(rhs, p) is not None:
            xs.append(x)
    return xs


def semaev_s3_val(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    x1, x2, x3 = x1 % p, x2 % p, x3 % p
    a_mod, b_mod = a % p, b % p
    term1 = ((x1 - x2) % p) ** 2 % p * (x3 * x3 % p) % p
    term2 = (2 * ((x1 + x2) % p * (x1 * x2 % p + a_mod) % p + 2 * b_mod) % p * x3) % p
    term3 = ((x1 * x2 - a_mod) % p) ** 2 % p
    term4 = (4 * b_mod % p * (x1 + x2) % p) % p
    return (term1 - term2 + term3 - term4) % p


def semaev_s4_val(x1: int, x2: int, x3: int, x4: int, a: int, b: int, p: int) -> int:
    x1, x2, x3, x4 = x1 % p, x2 % p, x3 % p, x4 % p
    a_mod, b_mod = a % p, b % p
    
    A1 = ((x1 - x2) % p) ** 2 % p
    B1 = (-2 * ((x1 + x2) % p * (x1 * x2 % p + a_mod) % p + 2 * b_mod) % p) % p
    C1 = (((x1 * x2 - a_mod) % p) ** 2 - 4 * b_mod * (x1 + x2) % p) % p
    
    A2 = ((x3 - x4) % p) ** 2 % p
    B2 = (-2 * ((x3 + x4) % p * (x3 * x4 % p + a_mod) % p + 2 * b_mod) % p) % p
    C2 = (((x3 * x4 - a_mod) % p) ** 2 - 4 * b_mod * (x3 + x4) % p) % p
    
    if A1 == 0 and A2 == 0:
        if B1 == 0 or B2 == 0:
            return 0
        z1 = (-C1 * pow(B1, p - 2, p)) % p
        z2 = (-C2 * pow(B2, p - 2, p)) % p
        return 0 if z1 == z2 else 1
    
    if A1 == 0:
        if B1 == 0:
            return 0
        z = (-C1 * pow(B1, p - 2, p)) % p
        val = (A2 * z * z + B2 * z + C2) % p
        return 0 if val == 0 else 1
    
    if A2 == 0:
        if B2 == 0:
            return 0
        z = (-C2 * pow(B2, p - 2, p)) % p
        val = (A1 * z * z + B1 * z + C1) % p
        return 0 if val == 0 else 1
    
    A1sq = (A1 * A1) % p
    A2sq = (A2 * A2) % p
    B1sq = (B1 * B1) % p
    B2sq = (B2 * B2) % p
    C1sq = (C1 * C1) % p
    C2sq = (C2 * C2) % p
    
    r = (A1sq * C2sq) % p
    r = (r - A1 * B1 % p * B2 % p * C2) % p
    r = (r + A1 * C1 % p * B2sq) % p
    r = (r - 2 * A1 * C1 % p * A2 % p * C2) % p
    r = (r + B1sq * A2 % p * C2) % p
    r = (r - B1 * C1 % p * A2 % p * B2) % p
    r = (r + C1sq * A2sq) % p
    
    return r


def semaev_s5_val(x1: int, x2: int, x3: int, x4: int, x5: int, a: int, b: int, p: int) -> int:
    x1, x2, x3, x4, x5 = x1 % p, x2 % p, x3 % p, x4 % p, x5 % p
    a_mod, b_mod = a % p, b % p
    
    A = ((x4 - x5) % p) ** 2 % p
    B = (-2 * ((x4 + x5) % p * (x4 * x5 % p + a_mod) % p + 2 * b_mod) % p) % p
    C = (((x4 * x5 - a_mod) % p) ** 2 - 4 * b_mod * (x4 + x5) % p) % p
    
    roots = []
    if A == 0:
        if B == 0:
            return 0
        z = (-C * pow(B, p - 2, p)) % p
        roots.append(z)
    else:
        disc = (B * B - 4 * A * C) % p
        sqrt_disc = sqrt_mod_p(disc, p)
        if sqrt_disc is not None:
            z1 = ((-B + sqrt_disc) * pow(2 * A % p, p - 2, p)) % p
            z2 = ((-B - sqrt_disc) * pow(2 * A % p, p - 2, p)) % p
            roots.append(z1)
            if z2 != z1:
                roots.append(z2)
    
    for z in roots:
        if semaev_s4_val(x1, x2, x3, z, a, b, p) == 0:
            return 0
    return 1


def semaev_s6_val(x1: int, x2: int, x3: int, x4: int, x5: int, x6: int, a: int, b: int, p: int) -> int:
    x1, x2, x3, x4, x5, x6 = x1 % p, x2 % p, x3 % p, x4 % p, x5 % p, x6 % p
    a_mod, b_mod = a % p, b % p
    
    A = ((x5 - x6) % p) ** 2 % p
    B = (-2 * ((x5 + x6) % p * (x5 * x6 % p + a_mod) % p + 2 * b_mod) % p) % p
    C = (((x5 * x6 - a_mod) % p) ** 2 - 4 * b_mod * (x5 + x6) % p) % p
    
    roots = []
    if A == 0:
        if B == 0:
            return 0
        z = (-C * pow(B, p - 2, p)) % p
        roots.append(z)
    else:
        disc = (B * B - 4 * A * C) % p
        sqrt_disc = sqrt_mod_p(disc, p)
        if sqrt_disc is not None:
            z1 = ((-B + sqrt_disc) * pow(2 * A % p, p - 2, p)) % p
            z2 = ((-B - sqrt_disc) * pow(2 * A % p, p - 2, p)) % p
            roots.append(z1)
            if z2 != z1:
                roots.append(z2)
    
    for z in roots:
        if semaev_s5_val(x1, x2, x3, x4, z, a, b, p) == 0:
            return 0
    return 1


def find_relations_m4(xs: List[int], a: int, b: int, p: int) -> List[Tuple[int, int, int, int]]:
    n = len(xs)
    relations = []
    for i1 in range(n):
        x1 = xs[i1]
        for i2 in range(i1 + 1, n):
            x2 = xs[i2]
            for i3 in range(i2 + 1, n):
                x3 = xs[i3]
                for i4 in range(i3 + 1, n):
                    x4 = xs[i4]
                    if semaev_s4_val(x1, x2, x3, x4, a, b, p) == 0:
                        relations.append((x1, x2, x3, x4))
                        if len(relations) >= MAX_RELATIONS_M4:
                            return relations
    return relations


def find_relations_m5(xs: List[int], a: int, b: int, p: int) -> List[Tuple[int, ...]]:
    n = len(xs)
    relations = set()
    s4_roots = defaultdict(list)
    
    for i1 in range(n):
        x1 = xs[i1]
        for i2 in range(i1 + 1, n):
            x2 = xs[i2]
            for i3 in range(i2 + 1, n):
                x3 = xs[i3]
                for z in xs:
                    if z in (x1, x2, x3):
                        continue
                    if semaev_s4_val(x1, x2, x3, z, a, b, p) == 0:
                        s4_roots[(x1, x2, x3)].append(z)
    
    for (x1, x2, x3), z_list in s4_roots.items():
        for z in z_list:
            for i4 in range(n):
                x4 = xs[i4]
                if x4 in (x1, x2, x3, z):
                    continue
                for i5 in range(i4 + 1, n):
                    x5 = xs[i5]
                    if x5 in (x1, x2, x3, z, x4):
                        continue
                    if semaev_s3_val(z, x4, x5, a, b, p) == 0:
                        tup = tuple(sorted([x1, x2, x3, x4, x5]))
                        relations.add(tup)
                        if len(relations) >= MAX_RELATIONS_M5:
                            return list(relations)
    
    return list(relations)


def find_relations_m6(xs: List[int], a: int, b: int, p: int) -> List[Tuple[int, ...]]:
    n = len(xs)
    relations = set()
    s5_roots = defaultdict(list)
    
    for i1 in range(n):
        x1 = xs[i1]
        for i2 in range(i1 + 1, n):
            x2 = xs[i2]
            for i3 in range(i2 + 1, n):
                x3 = xs[i3]
                for i4 in range(i3 + 1, n):
                    x4 = xs[i4]
                    for z in xs:
                        if z in (x1, x2, x3, x4):
                            continue
                        if semaev_s5_val(x1, x2, x3, x4, z, a, b, p) == 0:
                            s5_roots[(x1, x2, x3, x4)].append(z)
    
    for (x1, x2, x3, x4), z_list in s5_roots.items():
        for z in z_list:
            for i5 in range(n):
                x5 = xs[i5]
                if x5 in (x1, x2, x3, x4, z):
                    continue
                for i6 in range(i5 + 1, n):
                    x6 = xs[i6]
                    if x6 in (x1, x2, x3, x4, z, x5):
                        continue
                    if semaev_s3_val(z, x5, x6, a, b, p) == 0:
                        tup = tuple(sorted([x1, x2, x3, x4, x5, x6]))
                        relations.add(tup)
                        if len(relations) >= MAX_RELATIONS_M6:
                            return list(relations)
    
    return list(relations)


def build_hypergraph(relations: List[Tuple[int, ...]], m: int) -> Dict[int, Set[Tuple[int, ...]]]:
    hypergraph = defaultdict(set)
    for rel in relations:
        for v in rel:
            hypergraph[v].add(rel)
    return hypergraph


def two_core_pruning(hypergraph: Dict[int, Set[Tuple[int, ...]]], m: int) -> Tuple[Dict[int, Set[Tuple[int, ...]]], int, int]:
    hg = {v: set(edges) for v, edges in hypergraph.items()}
    degree = {v: len(edges) for v, edges in hg.items()}
    queue = deque([v for v, d in degree.items() if d < 2])
    removed = set()
    
    while queue:
        v = queue.popleft()
        if v in removed:
            continue
        removed.add(v)
        for edge in list(hg[v]):
            for u in edge:
                if u != v and u in hg:
                    hg[u].discard(edge)
                    new_deg = len(hg[u])
                    if new_deg < 2 and u not in removed:
                        queue.append(u)
        hg[v].clear()
    
    hg = {v: edges for v, edges in hg.items() if edges}
    return hg, len(removed), len(hypergraph)


def avg_degree(hypergraph: Dict[int, Set[Tuple[int, ...]]]) -> float:
    if not hypergraph:
        return 0.0
    total_deg = sum(len(edges) for edges in hypergraph.values())
    return total_deg / len(hypergraph)


def perron_eigenvalue_proxy(hypergraph: Dict[int, Set[Tuple[int, ...]]], m: int) -> float:
    if not hypergraph:
        return 0.0
    
    vertices = list(hypergraph.keys())
    v_to_idx = {v: i for i, v in enumerate(vertices)}
    edges = set()
    for v_edges in hypergraph.values():
        edges.update(v_edges)
    edges = list(edges)
    
    n = len(vertices)
    e = len(edges)
    
    if n == 0 or e == 0:
        return 0.0
    
    x = [1.0] * n
    for _ in range(20):
        y = [0.0] * e
        for ei, edge in enumerate(edges):
            s = 0.0
            for v in edge:
                s += x[v_to_idx[v]]
            y[ei] = s
        
        x_new = [0.0] * n
        for ei, edge in enumerate(edges):
            y_val = y[ei]
            for v in edge:
                x_new[v_to_idx[v]] += y_val
        
        norm = math.sqrt(sum(v * v for v in x_new))
        if norm == 0:
            return 0.0
        x = [v / norm for v in x_new]
    
    y = [0.0] * e
    for ei, edge in enumerate(edges):
        s = 0.0
        for v in edge:
            s += x[v_to_idx[v]]
        y[ei] = s
    lambda_est = sum(v * v for v in y)
    return math.sqrt(lambda_est)


def relation_matrix_rank(relations: List[Tuple[int, ...]], m: int, p: int) -> int:
    if not relations:
        return 0
    
    all_xs = set()
    for rel in relations:
        all_xs.update(rel)
    all_xs = sorted(all_xs)
    num_x = len(all_xs)
    x_to_col = {x: i for i, x in enumerate(all_xs)}
    
    rows = []
    for rel in relations:
        row = [0] * num_x
        for x in rel:
            row[x_to_col[x]] = 1
        rows.append(row)
    
    rank = 0
    row_idx = 0
    for col in range(num_x):
        pivot = -1
        for r in range(row_idx, len(rows)):
            if rows[r][col] % p != 0:
                pivot = r
                break
        if pivot == -1:
            continue
        
        rows[row_idx], rows[pivot] = rows[pivot], rows[row_idx]
        
        inv = pow(rows[row_idx][col], p - 2, p)
        for c in range(col, num_x):
            rows[row_idx][c] = (rows[row_idx][c] * inv) % p
        
        for r in range(len(rows)):
            if r != row_idx and rows[r][col] != 0:
                factor = rows[r][col]
                for c in range(col, num_x):
                    rows[r][c] = (rows[r][c] - factor * rows[row_idx][c]) % p
        
        row_idx += 1
        rank += 1
        if row_idx >= len(rows):
            break
    
    return rank


def process_curve(p: int, b: int, r: int, rhs_base: List[int]) -> Dict:
    print(f"  Processing p={p}, b={b}, r={r}")
    
    # Optimized bounds for meaningful results:
    # m=4: ~r^(1/3) * 3, m=5: ~r^(1/3), m=6: ~r^(1/3)
    bound_m4 = min(int(r ** (1/3)) * 3 + 2, 100)
    bound_m5 = min(int(r ** (1/3)) + 2, 40)
    bound_m6 = min(int(r ** (1/3)) + 2, 30)
    
    print(f"    Bounds: m4={bound_m4}, m5={bound_m5}, m6={bound_m6}")
    
    xs_m4 = get_factor_base_from_rhs(rhs_base, p, b, bound_m4)
    xs_m5 = get_factor_base_from_rhs(rhs_base, p, b, bound_m5)
    xs_m6 = get_factor_base_from_rhs(rhs_base, p, b, bound_m6)
    
    print(f"    Factor base sizes: m4={len(xs_m4)}, m5={len(xs_m5)}, m6={len(xs_m6)}")
    
    # Verify curve order
    N = curve_order_from_rhs(rhs_base, p, b)
    assert N == r, f"Point count certification failed: {N} != {r}"
    
    # Find generator and verify scalar mult
    gen = None
    for x in range(p):
        rhs = (rhs_base[x] + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None:
            res = scalar_mult(r, (x, y), A, b, p)
            if res is None:
                gen = (x, y)
                break
    assert gen is not None, "No generator found"
    
    results = {"m": {}}
    
    for m in [4, 5, 6]:
        print(f"    Computing S_{m} relations...")
        t0 = time.time()
        if m == 4:
            xs = xs_m4
        elif m == 5:
            xs = xs_m5
        else:
            xs = xs_m6
        
        if len(xs) < m:
            print(f"    Not enough points in factor base ({len(xs)} < {m})")
            results["m"][m] = {
                "num_relations": 0,
                "num_vertices_original": 0,
                "num_vertices_pruned": 0,
                "pruning_fraction": 0.0,
                "avg_degree": 0.0,
                "perron_eigenvalue_proxy": 0.0,
                "relation_matrix_rank": 0,
            }
            continue
        
        if m == 4:
            relations = find_relations_m4(xs, A, b, p)
        elif m == 5:
            relations = find_relations_m5(xs, A, b, p)
        else:
            relations = find_relations_m6(xs, A, b, p)
        elapsed = time.time() - t0
        print(f"    Found {len(relations)} relations in {elapsed:.3f}s")
        
        # Build hypergraph
        hg = build_hypergraph(relations, m)
        
        # 2-core pruning
        hg_pruned, removed, original_vertices = two_core_pruning(hg, m)
        pruning_fraction = removed / original_vertices if original_vertices > 0 else 0.0
        
        # Statistics
        avg_deg = avg_degree(hg_pruned)
        perron = perron_eigenvalue_proxy(hg_pruned, m)
        
        pruned_relations = set()
        for edges in hg_pruned.values():
            pruned_relations.update(edges)
        rank = relation_matrix_rank(list(pruned_relations), m, p)
        
        results["m"][m] = {
            "num_relations": len(relations),
            "num_vertices_original": original_vertices,
            "num_vertices_pruned": len(hg_pruned),
            "pruning_fraction": round(pruning_fraction, 6),
            "avg_degree": round(avg_deg, 6),
            "perron_eigenvalue_proxy": round(perron, 6),
            "relation_matrix_rank": rank,
        }
    
    return results


def main():
    print("T-10492: Semaev S_m hypergraph pruning census for m=4..6")
    print("=" * 60)
    
    all_results = []
    
    for p, b, r in CERTIFIED_CURVES:
        print(f"\nProcessing p={p}")
        print(f"  Selected curve: b={b}, r={r} (prime)")
        
        # Precompute RHS for this prime
        rhs_base = precompute_rhs(p)
        curve_result = process_curve(p, b, r, rhs_base)
        curve_result["p"] = p
        curve_result["b"] = b
        curve_result["r"] = r
        all_results.append(curve_result)
    
    output = {
        "task_id": "T-10492",
        "description": "Semaev S_m hypergraph pruning census for m=4,5,6 on certified prime-order curves",
        "curves": all_results,
        "primes": [p for p, _, _ in CERTIFIED_CURVES],
        "curve_form": "y^2 = x^3 + x + b",
    }
    
    print("\n" + "=" * 60)
    print("Summary:")
    for cr in all_results:
        print(f"  p={cr['p']}, b={cr['b']}, r={cr['r']}")
        for m in [4, 5, 6]:
            d = cr["m"][m]
            print(f"    m={m}: relations={d['num_relations']}, vertices={d['num_vertices_pruned']}/{d['num_vertices_original']}, "
                  f"prune={d['pruning_fraction']:.4f}, avg_deg={d['avg_degree']:.4f}, "
                  f"perron={d['perron_eigenvalue_proxy']:.4f}, rank={d['relation_matrix_rank']}")
    
    with open("results.json", "w") as f:
        json.dump(output, f, indent=2)
    
    summary = {
        "ok": True,
        "curves_processed": len(all_results),
        "results": {
            f"p{cr['p']}_b{cr['b']}_r{cr['r']}": {
                f"m{m}": {
                    "relations": cr["m"][m]["num_relations"],
                    "pruning_fraction": cr["m"][m]["pruning_fraction"],
                    "avg_degree": cr["m"][m]["avg_degree"],
                    "perron": cr["m"][m]["perron_eigenvalue_proxy"],
                    "rank": cr["m"][m]["relation_matrix_rank"],
                }
                for m in [4, 5, 6]
            }
            for cr in all_results
        }
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary))


if __name__ == "__main__":
    start_time = time.time()
    main()
    elapsed = time.time() - start_time
    print(f"\nTotal runtime: {elapsed:.2f}s")
    assert elapsed < 90, f"Runtime {elapsed:.2f}s exceeds 90s limit"