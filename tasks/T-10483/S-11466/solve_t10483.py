#!/usr/bin/env python3
"""
T-10483: Hypergraph 2-core pruning pseudorandomness of Semaev S_3 relations
for low-x interval factor bases on prime-order E(F_p).

Pure Python stdlib implementation targeting < 90s runtime.
"""

import math
import random
import sys
from typing import List, Tuple, Set, Dict

# --- Configuration ---
PRIMES = [10007, 15013, 20011, 25013, 30011, 35023]
A = 1
C = 50
SEED_BASE = 20261231

# Thresholds
MAX_PER_CURVE_Z = 3.0
MAX_POOLED_Z = 2.5


def tonelli_shanks(n: int, p: int) -> List[int]:
    """Find square roots of n mod p (p prime). Returns 0, 1, or 2 roots."""
    if n == 0:
        return [0]
    if p == 2:
        return [n]
    # Legendre symbol
    ls = pow(n, (p - 1) // 2, p)
    if ls == p - 1:
        return []
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return [r, p - r] if r != p - r else [r]
    # Factor p-1 = Q * 2^S
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # Find z which is a quadratic non-residue
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 0
        temp = t
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
            if i == m:
                return []
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return [r, p - r] if r != p - r else [r]


def is_quadratic_residue(n: int, p: int) -> bool:
    """Check if n is a quadratic residue mod p (including 0)."""
    if n % p == 0:
        return True
    return pow(n, (p - 1) // 2, p) == 1


def find_curve(p: int) -> Tuple[int, int]:
    """Find minimal b >= 1 such that y^2 = x^3 + x + b has prime order r != p."""
    for b in range(1, p):
        # Check non-singular: 4*a^3 + 27*b^2 != 0 mod p
        if (4 * A * A * A + 27 * b * b) % p == 0:
            continue
        # Count points using Schoof would be slow, but we can use the fact
        # that we need prime order. Let's compute order by point counting.
        # For these small primes, we can afford O(p) point counting.
        count = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + A * x + b) % p
            if rhs == 0:
                count += 1
            elif is_quadratic_residue(rhs, p):
                count += 2
        # Check if count is prime and != p
        if count != p and is_prime(count):
            return b, count
    raise ValueError(f"No suitable curve found for p={p}")


def is_prime(n: int) -> bool:
    """Miller-Rabin primality test (deterministic for n < 2^64)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic bases for n < 2^64
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def build_factor_base(p: int, b: int, k: int) -> List[int]:
    """Build F_int: k smallest x in [0, p-1] where x^3 + x + b is nonzero QR mod p."""
    valid_x = []
    for x in range(p):
        rhs = (x * x * x + A * x + b) % p
        if rhs != 0 and is_quadratic_residue(rhs, p):
            valid_x.append(x)
            if len(valid_x) == k:
                break
    if len(valid_x) < k:
        raise ValueError(f"Not enough valid x: got {len(valid_x)}, need {k}")
    return valid_x


def semaev_s3(x1: int, x2: int, x3: int, b: int, p: int) -> int:
    """Compute S_3(x1, x2, x3) mod p."""
    # S_3 = (x1 - x2)^2 * x3^2 - 2*((x1 + x2)(x1*x2 + 1) + 2b)*x3 + (x1*x2 - 1)^2 - 4b*(x1 + x2)
    term1 = ((x1 - x2) % p) ** 2 * (x3 * x3 % p) % p
    term2 = (2 * (((x1 + x2) % p) * ((x1 * x2 + 1) % p) % p + 2 * b) % p * x3) % p
    term3 = ((x1 * x2 - 1) % p) ** 2 % p
    term4 = (4 * b * ((x1 + x2) % p)) % p
    return (term1 - term2 + term3 - term4) % p


def enumerate_s3_hyperedges(factor_base: List[int], b: int, p: int) -> List[Tuple[int, int, int]]:
    """Enumerate all unordered triples {x1, x2, x3} with S_3 = 0 mod p."""
    # Build index map for fast lookup
    idx = {x: i for i, x in enumerate(factor_base)}
    n = len(factor_base)
    edges = []
    
    # Precompute S_3 for pairs (x1, x2) solving for x3
    # S_3 is quadratic in x3: A*x3^2 + B*x3 + C = 0 mod p
    # where A = (x1 - x2)^2, B = -2*((x1+x2)(x1*x2+1)+2b), C = (x1*x2-1)^2 - 4b(x1+x2)
    
    for i in range(n):
        x1 = factor_base[i]
        for j in range(i + 1, n):
            x2 = factor_base[j]
            A_coeff = ((x1 - x2) % p) ** 2 % p
            if A_coeff == 0:
                continue  # x1 == x2, but we have distinct elements
            B_coeff = (-2 * (((x1 + x2) % p) * ((x1 * x2 + 1) % p) % p + 2 * b)) % p
            C_coeff = (((x1 * x2 - 1) % p) ** 2 - 4 * b * ((x1 + x2) % p)) % p
            
            # Solve A*x3^2 + B*x3 + C = 0 mod p
            # Discriminant D = B^2 - 4AC
            D = (B_coeff * B_coeff - 4 * A_coeff * C_coeff) % p
            roots = tonelli_shanks(D, p)
            if not roots:
                continue
            # x3 = (-B ± sqrt(D)) / (2A)
            inv_2A = pow((2 * A_coeff) % p, p - 2, p)
            for sqrtD in roots:
                for sign in (1, -1):
                    x3 = ((-B_coeff + sign * sqrtD) % p) * inv_2A % p
                    if x3 in idx:
                        k = idx[x3]
                        if k > j:  # Ensure unordered triple with i < j < k
                            edges.append((x1, x2, x3))
    return edges


def compute_2core(vertices: List[int], edges: List[Tuple[int, int, int]]) -> Tuple[List[int], List[Tuple[int, int, int]]]:
    """Iteratively prune degree-0 and degree-1 vertices from 3-uniform hypergraph."""
    # Build adjacency
    v_to_edges = {v: [] for v in vertices}
    for ei, (x1, x2, x3) in enumerate(edges):
        v_to_edges[x1].append(ei)
        v_to_edges[x2].append(ei)
        v_to_edges[x3].append(ei)
    
    alive_v = set(vertices)
    alive_e = set(range(len(edges)))
    degree = {v: len(v_to_edges[v]) for v in vertices}
    
    # Queue of vertices to remove
    from collections import deque
    q = deque([v for v in vertices if degree[v] < 2])
    in_queue = set(q)
    
    while q:
        v = q.popleft()
        in_queue.discard(v)
        if v not in alive_v:
            continue
        if degree[v] >= 2:
            continue
        # Remove v
        alive_v.remove(v)
        for ei in v_to_edges[v]:
            if ei not in alive_e:
                continue
            alive_e.remove(ei)
            x1, x2, x3 = edges[ei]
            for u in (x1, x2, x3):
                if u in alive_v:
                    degree[u] -= 1
                    if degree[u] < 2 and u not in in_queue:
                        q.append(u)
                        in_queue.add(u)
    
    surviving_vertices = sorted(alive_v)
    surviving_edges = [edges[ei] for ei in sorted(alive_e)]
    return surviving_vertices, surviving_edges


def sample_random_factor_base(all_valid_x: List[int], k: int, seed: int) -> List[int]:
    """Sample k distinct elements without replacement using given seed."""
    rng = random.Random(seed)
    return sorted(rng.sample(all_valid_x, k))


def get_all_valid_x(p: int, b: int) -> List[int]:
    """Get all x where x^3 + x + b is nonzero QR mod p."""
    valid = []
    for x in range(p):
        rhs = (x * x * x + A * x + b) % p
        if rhs != 0 and is_quadratic_residue(rhs, p):
            valid.append(x)
    return valid


def run_curve(p: int) -> Dict:
    """Process a single curve, return all statistics."""
    # Find curve parameters
    b, r = find_curve(p)
    k = int(math.floor(math.sqrt(1.5 * r)))
    
    # Build interval factor base
    F_int = build_factor_base(p, b, k)
    
    # Enumerate S_3 hyperedges for interval base
    edges_int = enumerate_s3_hyperedges(F_int, b, p)
    
    # Verify all edges satisfy S_3 = 0
    for x1, x2, x3 in edges_int:
        assert semaev_s3(x1, x2, x3, b, p) == 0, f"S_3 violation on p={p}"
    
    # Compute 2-core
    V2_int, E2_int = compute_2core(F_int, edges_int)
    
    # Verify min degree >= 2 in 2-core
    deg = {v: 0 for v in V2_int}
    for x1, x2, x3 in E2_int:
        deg[x1] += 1
        deg[x2] += 1
        deg[x3] += 1
    for v in V2_int:
        assert deg[v] >= 2, f"Degree < 2 in 2-core on p={p}"
    
    V_int = len(V2_int)
    E_int = len(E2_int)
    Delta_int = E_int - V_int
    
    # Get all valid x for random sampling
    all_valid = get_all_valid_x(p, b)
    assert len(all_valid) == (r - 1) // 2, f"Invalid count: {len(all_valid)} vs {(r-1)//2}"
    
    # Generate C random controls
    V_controls = []
    Delta_controls = []
    
    for c in range(C):
        seed = SEED_BASE + p + c
        F_rand = sample_random_factor_base(all_valid, k, seed)
        edges_rand = enumerate_s3_hyperedges(F_rand, b, p)
        
        # Verify edges
        for x1, x2, x3 in edges_rand:
            assert semaev_s3(x1, x2, x3, b, p) == 0
        
        V2_rand, E2_rand = compute_2core(F_rand, edges_rand)
        V_controls.append(len(V2_rand))
        Delta_controls.append(len(E2_rand) - len(V2_rand))
    
    # Statistics
    mu_V = sum(V_controls) / C
    mu_Delta = sum(Delta_controls) / C
    
    # Sample standard deviation (C-1 = 49 dof)
    s_V = math.sqrt(sum((v - mu_V) ** 2 for v in V_controls) / (C - 1))
    s_Delta = math.sqrt(sum((d - mu_Delta) ** 2 for d in Delta_controls) / (C - 1))
    
    # Z-scores
    z_V = (V_int - mu_V) / s_V if s_V > 0 else 0.0
    z_Delta = (Delta_int - mu_Delta) / s_Delta if s_Delta > 0 else 0.0
    
    return {
        'p': p,
        'b': b,
        'r': r,
        'k': k,
        'V_int': V_int,
        'E_int': E_int,
        'Delta_int': Delta_int,
        'mu_V': mu_V,
        's_V': s_V,
        'z_V': z_V,
        'mu_Delta': mu_Delta,
        's_Delta': s_Delta,
        'z_Delta': z_Delta,
        'V_controls': V_controls,
        'Delta_controls': Delta_controls,
    }


def main():
    print("T-10483: Hypergraph 2-core pruning pseudorandomness test")
    print("=" * 60)
    
    results = []
    
    for p in PRIMES:
        print(f"\nProcessing p={p}...")
        res = run_curve(p)
        results.append(res)
        print(f"  Curve: y^2 = x^3 + x + {res['b']} (mod {p})")
        print(f"  Order r = {res['r']} (prime, != p)")
        print(f"  k = floor(sqrt(1.5*r)) = {res['k']}")
        print(f"  Interval base 2-core: |V|={res['V_int']}, |E|={res['E_int']}, Delta={res['Delta_int']}")
        print(f"  Controls (C=50): mu_V={res['mu_V']:.3f}, s_V={res['s_V']:.3f}, z_V={res['z_V']:.3f}")
        print(f"                   mu_Delta={res['mu_Delta']:.3f}, s_Delta={res['s_Delta']:.3f}, z_Delta={res['z_Delta']:.3f}")
    
    # Stouffer pooled scores
    Z_V = sum(r['z_V'] for r in results) / math.sqrt(len(results))
    Z_Delta = sum(r['z_Delta'] for r in results) / math.sqrt(len(results))
    
    print("\n" + "=" * 60)
    print("SUMMARY")
    print("=" * 60)
    print(f"{'p':>6}  {'V_int':>6}  {'mu_V':>8}  {'s_V':>8}  {'z_V':>7}  {'Delta':>7}  {'mu_D':>8}  {'s_D':>8}  {'z_D':>7}")
    for r in results:
        print(f"{r['p']:6}  {r['V_int']:6}  {r['mu_V']:8.3f}  {r['s_V']:8.3f}  {r['z_V']:7.3f}  {r['Delta_int']:7}  {r['mu_Delta']:8.3f}  {r['s_Delta']:8.3f}  {r['z_Delta']:7.3f}")
    
    print(f"\nStouffer pooled Z_V    = {Z_V:.6f}")
    print(f"Stouffer pooled Z_Delta = {Z_Delta:.6f}")
    
    # Threshold checks
    max_zV = max(abs(r['z_V']) for r in results)
    max_zD = max(abs(r['z_Delta']) for r in results)
    
    print(f"\nThreshold checks:")
    print(f"  max |z_V(p)|    = {max_zV:.3f}  (<= 3.0: {'PASS' if max_zV <= 3.0 else 'FAIL'})")
    print(f"  max |z_Delta(p)| = {max_zD:.3f}  (<= 3.0: {'PASS' if max_zD <= 3.0 else 'FAIL'})")
    print(f"  |Z_V|           = {abs(Z_V):.3f}  (<= 2.5: {'PASS' if abs(Z_V) <= 2.5 else 'FAIL'})")
    print(f"  |Z_Delta|       = {abs(Z_Delta):.3f}  (<= 2.5: {'PASS' if abs(Z_Delta) <= 2.5 else 'FAIL'})")
    
    # Verify supercritical 2-core: |V(H_2)| > 0.5 * k
    for r in results:
        threshold = 0.5 * r['k']
        status = 'PASS' if r['V_int'] > threshold else 'FAIL'
        print(f"  p={r['p']}: |V|={r['V_int']} > 0.5*k={threshold:.1f} : {status}")
    
    # Overall verdict
    all_pass = (max_zV <= 3.0 and max_zD <= 3.0 and 
                abs(Z_V) <= 2.5 and abs(Z_Delta) <= 2.5)
    
    print(f"\nHypothesis: {'SUPPORTED' if all_pass else 'REFUTED'}")
    return all_pass


if __name__ == "__main__":
    import time
    start = time.time()
    ok = main()
    elapsed = time.time() - start
    print(f"\nTotal runtime: {elapsed:.2f}s")
    if elapsed > 90:
        print("WARNING: Runtime exceeded 90s target")
    sys.exit(0 if ok else 1)