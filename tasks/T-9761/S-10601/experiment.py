#!/usr/bin/env python3
"""
T-9761: Triangle clustering experiment on 4 prime-order elliptic curves.

Protocol:
1. Enumerate E(F_p) points, verify |E|=r_i
2. Set k_i = 2 * floor(sqrt(r_i)), F_I = negation-symmetric set of k_i points 
   having k_i/2 smallest distinct x-coordinates
3. Construct G(F_I): edge iff P+Q in F_I. Compute edge count, largest CC fraction, 
   exact triangle count T_3(F_I)
4. Repeat for T=20 random negation-symmetric subsets (seed 20261226), report mu, sigma, z_i
5. Verdict: CONFIRMED if z_i >= 3.0 on >=3 of 4 curves, else REFUTED
"""

import json
import math
import random
from collections import defaultdict

# ---- Elliptic curve arithmetic over F_p: y^2 = x^3 + x + b ----

def add_points(P, Q, p, a=1):
    """Add two points on y^2 = x^3 + a*x + b over F_p. Handles infinity."""
    O = None
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2 or (y1 + y2) % p != 0:
            return O  # P + (-P) = O but y mismatch
        # P == Q => double
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg_point(P, p):
    """Negate point P on the curve over F_p."""
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def mul_scalar(k, P, p, a=1):
    """Scalar multiplication using double-and-add."""
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = neg_point(P, p)
    result = None
    addend = P
    while k:
        if k & 1:
            result = add_points(result, addend, p, a)
        addend = add_points(addend, addend, p, a)
        k >>= 1
    return result


def points_on_curve(p, a=1, b=0):
    """Enumerate all affine points on y^2 = x^3 + a*x + b over F_p. Returns set of (x,y)."""
    pts = set()
    for x in range(p):
        rhs = (x**3 + a * x + b) % p
        # try to find y such that y^2 = rhs
        # for small p, brute force; for larger, use tonelli-shanks
        if rhs == 0:
            pts.add((x, 0))
        else:
            # check if quadratic residue
            if pow(rhs, (p - 1) // 2, p) == 1:
                # compute sqrt using tonelli-shanks
                y = tonelli_shanks(rhs, p)
                pts.add((x, y))
                pts.add((x, p - y))
    return pts


def tonelli_shanks(n, p):
    """Compute square root of n mod p (p prime). Assume n is a QR."""
    if n % p == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # Factor out powers of 2 from p-1
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # Find a non-residue
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


# ---- Curve data from the task ----

curves = [
    {"p": 4001, "a": 1, "b": 27, "r": 4019, "label": "E1"},
    {"p": 8009, "a": 1, "b": 77, "r": 7919, "label": "E2"},
    {"p": 12007, "a": 1, "b": 28, "r": 12043, "label": "E3"},
    {"p": 16001, "a": 1, "b": 26, "r": 15859, "label": "E4"},
]

SEED = 20261226
T_BASELINE = 20


def build_factor_base(points, p, k, smallest_x=True):
    """Build negation-symmetric factor base of size k with smallest x-coordinates.
    points: set of all affine points on the curve
    k: desired size (even, negation-symmetric so k/2 points with their negations)
    Returns: set of points (negation-symmetric), dict mapping x -> [pos, neg] chosen
    """
    # Group points by x-coordinate (each x has 2 points: (x,y) and (x,-y))
    by_x = defaultdict(list)
    for (x, y) in points:
        by_x[x].append((x, y))
    
    # Sort x-coordinates
    sorted_x = sorted(by_x.keys())
    
    # Select k/2 smallest x-coordinates, take both y-values for each
    chosen_x = sorted_x[:k // 2]
    
    fb = set()
    for x in chosen_x:
        # Take both points at this x
        for pt in by_x[x]:
            fb.add(pt)
    
    # Sanity: should have exactly k points
    assert len(fb) == k, f"Expected k={k} points in factor base, got {len(fb)}"
    return fb


def compute_graph_stats(fb, p):
    """Compute edge count, largest CC fraction, and triangle count for the 3-term relation graph.
    fb: negation-symmetric factor base set
    p: prime
    Returns: (edge_count, max_cc_frac, triangle_count)
    """
    fb_list = list(fb)
    n = len(fb_list)
    fb_set = set(fb_list)
    
    # Build adjacency
    adj = defaultdict(set)
    # Map point to index for faster lookup
    point_to_idx = {pt: i for i, pt in enumerate(fb_list)}
    
    # For each pair P, Q in F, check if P+Q in F
    for i in range(n):
        Pi = fb_list[i]
        for j in range(i + 1, n):
            Qj = fb_list[j]
            PQ = add_points(Pi, Qj, p)
            if PQ is not None and PQ in fb_set:
                adj[i].add(j)
                adj[j].add(i)
    
    # Edge count
    edge_count = sum(len(nei) for nei in adj.values()) // 2
    
    # Largest connected component fraction
    visited = set()
    max_cc_size = 0
    for i in range(n):
        if i not in visited:
            # BFS
            queue = [i]
            visited.add(i)
            cc_size = 0
            while queue:
                v = queue.pop(0)
                cc_size += 1
                for w in adj[v]:
                    if w not in visited:
                        visited.add(w)
                        queue.append(w)
            max_cc_size = max(max_cc_size, cc_size)
    
    max_cc_frac = max_cc_size / n
    
    # Triangle count: for each edge (i,j), count common neighbors
    triangle_count = 0
    for i in range(n):
        for j in adj[i]:
            if j > i:
                common = adj[i] & adj[j]
                triangle_count += len(common)
    triangle_count //= 3  # each triangle counted 3 times (once per edge)
    
    return edge_count, max_cc_frac, triangle_count


def random_negation_symmetric_factor_base(points, p, k, seed):
    """Random negation-symmetric factor base of size k.
    Selects k/2 distinct x-coordinates uniformly at random, takes both y-values.
    """
    by_x = defaultdict(list)
    for (x, y) in points:
        by_x[x].append((x, y))
    
    sorted_x = sorted(by_x.keys())
    rng = random.Random(seed)
    
    # We need to sample k/2 distinct x-coordinates
    # But seed must be deterministic per curve; we'll handle seeding outside
    chosen_x = rng.sample(sorted_x, k // 2)
    
    fb = set()
    for x in chosen_x:
        for pt in by_x[x]:
            fb.add(pt)
    
    return fb


def main():
    results = {}
    
    for curve in curves:
        p = curve["p"]
        a = curve["a"]
        b = curve["b"]
        r = curve["r"]
        label = curve["label"]
        
        print(f"\n=== {label}: p={p}, r={r} ===")
        
        # 1. Enumerate points and verify |E| = r (includes point at infinity)
        all_pts = points_on_curve(p, a, b)
        total_pts = len(all_pts) + 1  # +1 for point at infinity O
        print(f"  Affine points enumerated: {len(all_pts)}, total |E(F_p)| = {total_pts}, expected r={r}")
        assert total_pts == r, f"Point count mismatch! Got total={total_pts} (affine={len(all_pts)}), expected {r}"
        
        # 2. Build smallest-x negation-symmetric factor base
        k = 2 * math.isqrt(r)  # floor(sqrt(r)) * 2
        print(f"  k = 2 * floor(sqrt(r)) = 2 * {math.isqrt(r)} = {k}")
        fb_I = build_factor_base(all_pts, p, k, smallest_x=True)
        print(f"  Factor base F_I: {len(fb_I)} points (k={k})")
        
        # 3. Compute graph stats for F_I
        edge_count, max_cc_frac, t3_I = compute_graph_stats(fb_I, p)
        print(f"  G(F_I) edge count: {edge_count}")
        print(f"  Largest CC fraction: {max_cc_frac} (={max_cc_frac}*{k}/{k})")
        print(f"  Triangle count T_3(F_I): {t3_I}")
        
        # 4. Baseline: T=20 random negation-symmetric subsets
        # We need deterministic seed per curve. Use seed 20261226 with curve-specific offset
        baseline_t3 = []
        for trial in range(T_BASELINE):
            # Each trial uses seed 20261226 + trial for deterministic but varying results
            trial_seed = SEED + trial
            fb_random = random_negation_symmetric_factor_base(all_pts, p, k, trial_seed)
            _, _, t3_random = compute_graph_stats(fb_random, p)
            baseline_t3.append(t3_random)
        
        mu = sum(baseline_t3) / len(baseline_t3)
        # Sample standard deviation (n-1 denominator)
        variance = sum((x - mu) ** 2 for x in baseline_t3) / (len(baseline_t3) - 1)
        sigma = math.sqrt(variance)
        z_I = (t3_I - mu) / sigma if sigma != 0 else 0
        
        print(f"  Baseline T_3 over {T_BASELINE} trials: {baseline_t3}")
        print(f"  Mean mu: {mu:.4f}, Sample sigma: {sigma:.4f}")
        print(f"  z_i = (T_3 - mu) / sigma = {z_I:.4f}")
        
        results[label] = {
            "p": p,
            "r": r,
            "k": k,
            "edge_count": edge_count,
            "max_cc_frac": max_cc_frac,
            "t3_I": t3_I,
            "baseline_t3": baseline_t3,
            "mu": mu,
            "sigma": sigma,
            "z_i": z_I,
        }
    
    # 5. Verdict
    confirmed_count = sum(1 for label, r in results.items() if r["z_i"] >= 3.0)
    print(f"\n=== VERDICT ===")
    print(f"Curves with z_i >= 3.0: {confirmed_count} of 4")
    for label, r in results.items():
        status = "CONFIRMED" if r["z_i"] >= 3.0 else "REFUTED"
        print(f"  {label}: z_i = {r['z_i']:.4f} -> {status}")
    
    if confirmed_count >= 3:
        verdict = "CONFIRMED"
    else:
        verdict = "REFUTED"
    print(f"Overall verdict: {verdict} (need >=3 of 4 curves with z_i >= 3.0)")
    
    # Output JSON for ecdlp submission
    output = {
        "verdict": verdict,
        "confirmed_curves": confirmed_count,
        "results": {label: {k: v for k, v in r.items() if k != "baseline_t3"} for label, r in results.items()},
    }
    print("\nJSON output:")
    print(json.dumps(output, indent=2))
    
    return output


if __name__ == "__main__":
    main()