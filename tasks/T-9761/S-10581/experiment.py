#!/usr/bin/env python3
"""
T-9761: Triangle clustering and giant-component size experiment.

For each prime-order curve E_i: y^2 = x^3 + x + b_i over F_p_i:
- Verify |E(F_p)| = r_i
- Build smallest-x negation-symmetric factor base F_I of size k_i = 2 * floor(sqrt(r_i))
- Compute 3-term relation graph G(F_I): edge iff P+Q in F_I
- Compute triangle count T_3(F_I)
- Baseline: T=20 random negation-symmetric subsets, seed 20261226
- Compute z_i = (T_3(F_I) - mu_i) / sigma_i
"""

import sys
import math
import random
from collections import defaultdict

# ---- Curve definitions ----

curves = [
    {"p": 4001, "a": 1, "b": 27, "r": 4019, "name": "E1"},
    {"p": 8009, "a": 1, "b": 77, "r": 7919, "name": "E2"},
    {"p": 12007, "a": 1, "b": 28, "r": 12043, "name": "E3"},
    {"p": 16001, "a": 1, "b": 26, "r": 15859, "name": "E4"},
]

# ---- Elliptic curve arithmetic over F_p ----

def modinv(a, p):
    """Modular inverse using pow."""
    return pow(a, -1, p)


def point_add(P, Q, p, a):
    """Add two points on y^2 = x^3 + a*x + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == y2:
            if y1 == 0:
                return None
            lam = (3 * pow(x1, 2, p) + a) * modinv(2 * y1, p) % p
        else:
            return None
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_negate(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


# ---- Tonelli-Shanks square root mod p ----

def sqrt_mod(n, p):
    """Compute square root of n mod p, or None if no sqrt exists."""
    n = n % p
    if n == 0:
        return 0
    # Check if n is a QR using Euler's criterion
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    # Factor out powers of 2 from p-1
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    if s == 1:
        # p ≡ 3 (mod 4)
        r = pow(n, (p + 1) // 4, p)
        return r
    # Find a non-residue z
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


# ---- 1. Verify |E(F_p)| = r for all curves ----

print("=" * 60)
print("STEP 1: Verify |E(F_p)| = r for all four curves")
print("=" * 60)

all_ok = True
for ci, c in enumerate(curves):
    p, a, b, r = c["p"], c["a"], c["b"], c["r"]
    # Enumerate points: for each x, compute rhs = x^3 + a*x + b mod p,
    # then find y such that y^2 = rhs using sqrt_mod
    affine_points = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            affine_points.append((x, y))
            if y != 0:
                affine_points.append((x, p - y))
    
    count = len(affine_points) + 1  # +1 for O
    ok = count == r
    if not ok:
        all_ok = False
    print(f"{c['name']}: p={p}, |E|={count}, expected={r}, {'OK' if ok else 'FAIL'}")

if all_ok:
    print("All curves verified: |E(F_p)| = r_i ✓\n")
else:
    print("Some curves failed verification!\n")

# ---- 2. Build smallest-x negation-symmetric factor base F_I ----

print("=" * 60)
print("STEP 2: Build smallest-x negation-symmetric factor bases F_I")
print("=" * 60)

for ci, c in enumerate(curves):
    p, a, b, r = c["p"], c["a"], c["b"], c["r"]
    k = 2 * int(math.floor(math.sqrt(r)))
    
    # Enumerate all affine points on the curve
    all_affine = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            all_affine.append((x, y))
            if y != 0:
                all_affine.append((x, p - y))
    
    # Negation-symmetric: for each point (x, y), its negation is (x, -y) = (x, p-y)
    # Already have both signs. Now we need to select k/2 smallest distinct x-coordinates.
    # A negation-symmetric set F means: if (x, y) in F, then (x, p-y) in F.
    # So we group by x-coordinate, and for each x we have a pair { (x, y), (x, p-y) }.
    
    # Group points by x-coordinate
    x_groups = defaultdict(list)
    for (x, y) in all_affine:
        x_groups[x].append((x, y))
    
    # For each x, we have either 1 point (if y=0) or 2 points (the pair)
    # We need to select k/2 x-values with the smallest x coordinates
    
    # Sort x values
    sorted_x = sorted(x_groups.keys())
    
    # Select the first k/2 x values
    selected_x = sorted_x[:k // 2]
    
    # Build the negation-symmetric factor base F_I
    F_I = set()
    for x in selected_x:
        pts = x_groups[x]
        for (px, py) in pts:
            F_I.add((px, py))
        # Ensure negation-symmetry: add both y and -y for each selected x
        # The groups already contain both, but let's be explicit
        for (px, py) in pts:
            neg = (px, (p - py) % p)
            F_I.add(neg)
    
    # Verify F_I is negation-symmetric and has size k
    assert len(F_I) == k, f"F_I size {len(F_I)} != expected {k}"
    for P in F_I:
        assert point_negate(P, p) in F_I, f"Not negation-symmetric: {P}"
    
    print(f"{c['name']}: p={p}, r={r}, k={k}, |F_I|={len(F_I)}, selected_x={selected_x}")
    
    # ---- 3. Construct G(F_I) and compute properties ----
    
    # Build point lookup for fast addition
    # Map from point to index
    F_list = list(F_I)
    point_to_idx = {P: i for i, P in enumerate(F_list)}
    
    # Compute edges: distinct P, Q in F_I are adjacent iff P+Q in F_I
    edge_count = 0
    adj = defaultdict(set)  # adjacency list
    
    for i in range(len(F_list)):
        for j in range(i + 1, len(F_list)):
            P = F_list[i]
            Q = F_list[j]
            R = point_add(P, Q, p, a)
            if R is not None and R in F_I:
                edge_count += 1
                adj[P].add(Q)
                adj[Q].add(P)
    
    print(f"  {c['name']}: |E(G(F_I))| = {edge_count}")
    
    # Largest connected component fraction
    # BFS/DFS to find connected components
    visited = set()
    max_cc_size = 0
    
    for P in F_list:
        if P not in visited:
            # BFS
            component = set()
            queue = [P]
            while queue:
                cur = queue.pop(0)
                if cur in visited:
                    continue
                visited.add(cur)
                component.add(cur)
                for neighbor in adj[cur]:
                    if neighbor not in visited:
                        queue.append(neighbor)
            max_cc_size = max(max_cc_size, len(component))
    
    cc_fraction = max_cc_size / k
    print(f"  {c['name']}: largest CC fraction = {cc_fraction} ({max_cc_size}/{k})")
    
    # Exact triangle count T_3(F_I)
    # A triangle is three distinct vertices P, Q, R such that P+Q in F, Q+R in F, R+P in F
    # For each edge (P, Q), count common neighbors R such that P+R in F and Q+R in F
    # But we need to count each triangle once (3 edges, so divide by 3 at the end)
    
    triangle_count = 0
    seen_triangles = set()
    
    for i in range(len(F_list)):
        for j in range(i + 1, len(F_list)):
            if F_list[j] not in adj[F_list[i]]:
                continue
            P = F_list[i]
            Q = F_list[j]
            # Find common neighbors R of P and Q such that P+R in F_I and Q+R in F_I
            # Actually, R must be adjacent to both P and Q
            common = adj[P] & adj[Q]
            for R in common:
                # Check that P+Q, Q+R, R+P are all in F_I
                # Already have P+Q in F_I (since edge exists)
                # Check Q+R and R+P
                # Actually, if R is a common neighbor, then P+R in F_I and Q+R in F_I by definition
                # But we also need R+P = P+R in F_I, which is the same
                # So we just need to count unique triangles
                triangle = tuple(sorted([P, Q, R]))
                if triangle not in seen_triangles:
                    seen_triangles.add(triangle)
                    triangle_count += 1
    
    print(f"  {c['name']}: triangle count T_3(F_I) = {triangle_count}")
    print()

# ---- 4. Baseline: T=20 random negation-symmetric subsets ----

print("=" * 60)
print("STEP 4: Baseline - T=20 random negation-symmetric subsets")
print("seed = 20261226")
print("=" * 60)

random.seed(20261226)

baseline_results = []

for ci, c in enumerate(curves):
    p, a, b, r = c["p"], c["a"], c["b"], c["r"]
    k = 2 * int(math.floor(math.sqrt(r)))
    
    # Enumerate all affine points
    all_affine = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            all_affine.append((x, y))
            if y != 0:
                all_affine.append((x, p - y))
    
    # Group by x
    x_groups = defaultdict(list)
    for (x, y) in all_affine:
        x_groups[x].append((x, y))
    
    # For random negation-symmetric subset of size k:
    # Sample k/2 distinct x-coordinates uniformly from all x_groups
    all_x = sorted(x_groups.keys())
    
    tri_counts = []
    
    for trial in range(20):
        # Sample k/2 distinct x-coordinates
        selected_x = random.sample(all_x, k // 2)
        
        # Build random negation-symmetric subset F of size k
        F = set()
        for x in selected_x:
            pts = x_groups[x]
            for (px, py) in pts:
                F.add((px, py))
            for (px, py) in pts:
                neg = (px, (p - py) % p)
                F.add(neg)
        
        # Construct G(F) and compute T_3(F)
        F_list = list(F)
        point_to_idx = {P: i for i, P in enumerate(F_list)}
        
        # Compute edges
        edge_count = 0
        adj = defaultdict(set)
        
        for i in range(len(F_list)):
            for j in range(i + 1, len(F_list)):
                P = F_list[i]
                Q = F_list[j]
                R = point_add(P, Q, p, a)
                if R is not None and R in F:
                    edge_count += 1
                    adj[P].add(Q)
                    adj[Q].add(P)
        
        # Find connected components
        visited = set()
        max_cc_size = 0
        
        for P in F_list:
            if P not in visited:
                component = set()
                queue = [P]
                while queue:
                    cur = queue.pop(0)
                    if cur in visited:
                        continue
                    visited.add(cur)
                    component.add(cur)
                    for neighbor in adj[cur]:
                        if neighbor not in visited:
                            queue.append(neighbor)
                max_cc_size = max(max_cc_size, len(component))
        
        # Count triangles
        seen_triangles = set()
        trial_triangles = 0
        
        for i in range(len(F_list)):
            for j in range(i + 1, len(F_list)):
                if F_list[j] not in adj[F_list[i]]:
                    continue
                P = F_list[i]
                Q = F_list[j]
                common = adj[P] & adj[Q]
                for R in common:
                    triangle = tuple(sorted([P, Q, R]))
                    if triangle not in seen_triangles:
                        seen_triangles.add(triangle)
                        trial_triangles += 1
        
        tri_counts.append(trial_triangles)
    
    mu = sum(tri_counts) / len(tri_counts)
    # Sample standard deviation (n-1 denominator)
    sigma = math.sqrt(sum((t - mu) ** 2 for t in tri_counts) / (len(tri_counts) - 1))
    z = (triangle_count - mu) / sigma if sigma > 0 else 0
    
    baseline_results.append((mu, sigma, z, tri_counts))
    print(f"{c['name']}: mu={mu:.2f}, sigma={sigma:.2f}, z={z:.2f}")
    for i, t in enumerate(tri_counts):
        print(f"  trial {i+1}: T_3 = {t}")

print("\n" + "=" * 60)
print("SUMMARY")
print("=" * 60)

for ci, c in enumerate(curves):
    mu, sigma, z, tri_counts = baseline_results[ci]
    verdict = "CONFIRMED" if z >= 3.0 else "REFUTED"
    print(f"{c['name']}: z={z:.2f} -> {verdict}")

# Check if hypothesis is confirmed: at least 3 of 4 curves have z >= 3.0
confirmed_count = sum(1 for _, _, z, _ in baseline_results if z >= 3.0)
print(f"\nTotal curves with z >= 3.0: {confirmed_count}/4")
if confirmed_count >= 3:
    print("Hypothesis CONFIRMED: at least 3 of 4 curves exceed z >= 3.0 threshold")
else:
    print("Hypothesis REFUTED: fewer than 3 of 4 curves exceed z >= 3.0 threshold")
