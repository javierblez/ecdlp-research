"""
T-9761: Triangle clustering and giant-component size experiment
for sqrt(r)-sized x-interval factor bases on prime-order E(F_p)
"""
import math
import random
from collections import defaultdict

# ---- Elliptic curve arithmetic over F_p ----

def modinv(a, m):
    """Modular inverse using Python's built-in pow."""
    return pow(a, -1, m)

def point_add(P, Q, p, a):
    """Add two points on y^2 = x^3 + a*x + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2:
            return None  # P + (-P) = O
        # Point doubling
        lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def point_negate(P, p):
    """Negate a point on elliptic curve over F_p."""
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

def point_mul(k, P, p, a):
    """Scalar multiplication using double-and-add."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = point_negate(P, p)
        k = -k
    result = None
    addend = P
    while k:
        if k & 1:
            result = point_add(result, addend, p, a)
        addend = point_add(addend, addend, p, a)
        k >>= 1
    return result

def cubic_val(x, a, b, p):
    """Compute x^3 + a*x + b mod p."""
    return (x * x * x + a * x + b) % p

def sqrt_mod_tonelli_shanks(n, p):
    """Compute square root of n mod p using Tonelli-Shanks algorithm."""
    if n % p == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None  # no sqrt exists
    # Simple case: p ≡ 3 (mod 4)
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # Tonelli-Shanks for p ≡ 1 (mod 4)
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

# ---- Curve parameters ----

curves = [
    {"p": 4001, "a": 1, "b": 27, "r": 4019, "id": 1},
    {"p": 8009, "a": 1, "b": 77, "r": 7919, "id": 2},
    {"p": 12007, "a": 1, "b": 28, "r": 12043, "id": 3},
    {"p": 16001, "a": 1, "b": 26, "r": 15859, "id": 4},
]

# ---- 1. Enumerate points and verify group order ----

all_points = {}  # curve_id -> list of affine points

for curve in curves:
    p = curve["p"]
    a = curve["a"]
    b = curve["b"]
    points = []
    for x in range(p):
        val = cubic_val(x, a, b, p)
        sqrt_res = sqrt_mod_tonelli_shanks(val, p)
        if sqrt_res is not None:
            y1 = sqrt_res
            y2 = p - sqrt_res
            if y1 == 0:
                points.append((x, 0))
            else:
                points.append((x, y1))
                if y1 != y2:
                    points.append((x, y2))
    all_points[curve["id"]] = points
    print(f"Curve E_{curve['id']}: p={p}, affine points found={len(points)}, expected r-1={curve['r']-1}")
    # |E(F_p)| = r includes point at infinity; affine points = r - 1

# ---- 2. Build negation-symmetric factor base F_I ----

def build_factor_base(points, curve_id):
    """Build negation-symmetric factor base with smallest x-coordinates.
    Returns: sorted list of points in F_I, and k = len(F_I).
    """
    pts = all_points[curve_id]
    # Sort by x-coordinate, then by y
    pts_sorted = sorted(pts, key=lambda pt: (pt[0], pt[1]))
    r = curves[curve_id - 1]["r"]
    k = 2 * int(math.isqrt(r))  # k = 2 * floor(sqrt(r))
    half_k = k // 2
    
    # Select smallest x-coordinates: take first half_k distinct x values
    selected = []
    seen_x = set()
    for pt in pts_sorted:
        x = pt[0]
        if x not in seen_x and len(selected) < half_k:
            seen_x.add(x)
            selected.append(pt)
    
    # Build negation-symmetric set: for each selected (x,y), include both (x,y) and (x,-y)
    factor_base = set()
    for pt in selected:
        factor_base.add(pt)
        neg = point_negate(pt, curves[curve_id - 1]["p"])
        factor_base.add(neg)
    
    # Convert to sorted list
    F_I = sorted(factor_base)
    assert len(F_I) == k, f"Factor base size mismatch on curve {curve_id}: got {len(F_I)}, expected {k}"
    return F_I, k

# ---- 3. Build 3-term relation graph and compute metrics ----

def build_graph_and_metrics(factor_base, curve_id):
    """Build G(F) and compute edge count, largest CC fraction, triangle count.
    factor_base: sorted list of affine points (excluding O)
    """
    p = curves[curve_id - 1]["p"]
    a = curves[curve_id - 1]["a"]
    F = factor_base  # already a list
    k = len(F)
    
    # Build point-to-index mapping for quick lookup
    point_to_idx = {P: i for i, P in enumerate(F)}
    
    # Build adjacency list using indices
    adj = [set() for _ in range(k)]
    edge_count = 0
    for i in range(k):
        Pi = F[i]
        for j in range(i + 1, k):
            Qj = F[j]
            P_plus_Q = point_add(Pi, Qj, p, a)
            if P_plus_Q is not None and P_plus_Q in point_to_idx:
                idx = point_to_idx[P_plus_Q]
                if idx != i and idx != j:
                    edge_count += 1
                    adj[i].add(j)
                    adj[j].add(i)
    
    # Largest connected component fraction
    visited = [False] * k
    max_cc_size = 0
    for i in range(k):
        if not visited[i]:
            # BFS
            queue = [i]
            cc_size = 0
            while queue:
                node = queue.pop()
                if visited[node]:
                    continue
                visited[node] = True
                cc_size += 1
                for neighbor in adj[node]:
                    if not visited[neighbor]:
                        queue.append(neighbor)
            max_cc_size = max(max_cc_size, cc_size)
    
    c_max_fraction = max_cc_size / k if k > 0 else 0
    
    # Exact triangle count
    # T_3(F) = number of unordered triangles (3-cliques) in G(F)
    # A triangle on vertices i,j,k exists if edges (i,j), (j,k), (k,i) all exist
    triangle_count = 0
    for i in range(k):
        for j in adj[i]:
            if j > i:  # each edge once
                for l in adj[j]:
                    if l > j and l in adj[i]:
                        triangle_count += 1
    
    return edge_count, c_max_fraction, triangle_count

# ---- 4. Random negation-symmetric subsets ----

def random_negation_symmetric_subset(points, curve_id, global_seed):
    """Generate a random negation-symmetric subset of size k.
    Samples k/2 distinct x-coordinates uniformly from available x-coordinates,
    using deterministic seed global_seed for reproducibility.
    """
    r = curves[curve_id - 1]["r"]
    k = 2 * int(math.isqrt(r))
    half_k = k // 2
    p = curves[curve_id - 1]["p"]
    
    # Set the random seed for this curve trial
    random.seed(global_seed + curve_id)
    
    # Get all points and group by x-coordinate
    pts = points  # all_points[curve_id]
    x_groups = {}
    for pt in pts:
        x = pt[0]
        if x not in x_groups:
            x_groups[x] = []
        x_groups[x].append(pt)
    
    # Get list of distinct x-coordinates (sorted for determinism)
    distinct_x = sorted(x_groups.keys())
    
    # Randomly select half_k distinct x-coordinates
    selected_x = random.sample(distinct_x, half_k)
    selected_x.sort()  # sort for deterministic output
    
    # Build negation-symmetric subset
    subset = set()
    for x in selected_x:
        group = x_groups[x]
        if len(group) == 1:
            # Only one point (y=0 case): include it and its negation (same point)
            pt = group[0]
            subset.add(pt)
            subset.add(point_negate(pt, p))
        else:
            # Two points (y and -y): include both, and their negations
            for pt in group:
                subset.add(pt)
                subset.add(point_negate(pt, p))
    
    # Convert to sorted list
    return sorted(subset)

# ---- Main experiment ----

print("=" * 60)
print("T-9761 Triangle Clustering Experiment")
print("=" * 60)

results = {}

for curve in curves:
    cid = curve["id"]
    print(f"\n=== Curve E_{cid} ===")
    p = curve["p"]
    a = curve["a"]
    b = curve["b"]
    r = curve["r"]
    
    # Step 1 already done above - verify points
    pts = all_points[cid]
    
    # Step 2: Build factor base F_I
    F_I, k = build_factor_base(pts, cid)
    print(f"k = {k}, |F_I| = {len(F_I)}")
    print(f"Smallest-x factor base points (first 5): {F_I[:5]}")
    
    # Step 3: Build graph and compute metrics for F_I
    edge_count, c_max, t3_FI = build_graph_and_metrics(F_I, cid)
    print(f"G(F_I): edges={edge_count}, largest CC fraction={c_max:.4f}, T_3={t3_FI}")
    
    # Step 4: Baseline with 20 random negation-symmetric subsets
    # Use deterministic seed 20261226; each trial gets a different seed derived from it
    triangle_counts = []
    
    for trial in range(20):
        trial_seed = 20261226 + trial  # different seed per trial, still deterministic
        F_random = random_negation_symmetric_subset(pts, cid, trial_seed)
        edge_r, c_max_r, t3_r = build_graph_and_metrics(F_random, cid)
        triangle_counts.append(t3_r)
        if trial < 3:
            print(f"  Random trial {trial+1}: T_3={t3_r}")
    
    mu = sum(triangle_counts) / len(triangle_counts)
    # Sample standard deviation (n-1 denominator)
    variance = sum((t - mu) ** 2 for t in triangle_counts) / (len(triangle_counts) - 1)
    sigma = math.sqrt(variance)
    z_i = (t3_FI - mu) / sigma if sigma > 0 else 0
    
    print(f"Baseline over 20 random subsets: mu={mu:.4f}, sigma={sigma:.4f}, z_i={z_i:.4f}")
    print(f"  Triangle counts: {sorted(triangle_counts)}")
    
    results[cid] = {
        "k": k,
        "edge_count": edge_count,
        "c_max": c_max,
        "t3_FI": t3_FI,
        "mu": mu,
        "sigma": sigma,
        "z_i": z_i,
        "triangle_counts": triangle_counts,
    }

# ---- Summary ----
print("\n" + "=" * 60)
print("SUMMARY")
print("=" * 60)

confirm_count = 0
for cid in sorted(results.keys()):
    r = results[cid]
    status = "CONFIRMED" if r["z_i"] >= 3.0 else "REFUTED"
    if r["z_i"] >= 3.0:
        confirm_count += 1
    print(f"E_{cid}: z_i={r['z_i']:.4f} -> {status}")
    print(f"  k={r['k']}, T_3(F_I)={r['t3_FI']}, mu={r['mu']:.4f}, sigma={r['sigma']:.4f}")

print(f"\n{confirm_count} of 4 curves have z_i >= 3.0")
if confirm_count >= 3:
    print("Hypothesis: CONFIRMED (at least 3 of 4 curves exceed z >= 3.0)")
else:
    print("Hypothesis: REFUTED (fewer than 3 of 4 curves exceed z >= 3.0)")