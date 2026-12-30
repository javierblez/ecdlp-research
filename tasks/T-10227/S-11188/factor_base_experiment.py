"""T-10227: Factor-base m=2 decomposition coverage uniformity experiment."""
import json
import math
import random
import sys

# Fix random seeds for reproducibility
random.seed(42)
sys.setrecursionlimit(10000)

def is_prime(n):
    """Simple primality test."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True

def generate_prime_order_curves(min_p=1009, max_p=10007, num_curves=6):
    """Generate prime-order elliptic curves over prime fields."""
    curves = []
    p = min_p
    while len(curves) < num_curves and p <= max_p:
        if not is_prime(p):
            p += 1
            continue
        # Try to find a, b such that the curve has prime order
        for a in range(2, p - 1):
            for b in range(1, p - 1):
                # Count points using the formula
                count = 1  # point at infinity
                for x in range(p):
                    y2 = (x**3 + a*x + b) % p
                    if y2 == 0:
                        count += 1
                    else:
                        # Check if y2 is a quadratic residue mod p
                        if pow(y2, (p - 1) // 2, p) == 1:
                            count += 2
                r = count
                if r > 3 and is_prime(r):
                    # Hasse bound: |p + 1 - r| <= 2*sqrt(p)
                    if abs(p + 1 - r) <= 2 * math.isqrt(p):
                        curves.append((p, a, b, r))
                        break
            if len(curves) >= num_curves:
                break
        p += 1
    return curves

def build_factor_base_interval(p, N):
    """Build interval factor base: first N valid x-coordinates."""
    return list(range(N))

def build_factor_base_square_x(p, N):
    """Build square-x factor base: first N distinct valid x = u^2 mod p."""
    F = []
    seen = set()
    u = 1
    while len(F) < N and u < p:
        x = (u * u) % p
        if x not in seen:
            seen.add(x)
            F.append(x)
        u += 1
    return F

def build_random_factor_base(p, N):
    """Build random factor base: N random distinct x-coordinates."""
    x_vals = list(range(p))
    random.seed(42)
    random.shuffle(x_vals)
    return sorted(x_vals[:N])

def compute_u2_counts(F, p):
    """Compute U_2(R) = number of unordered pairs {P1, P2} in F with P1 + P2 = R."""
    # F is a list of x-coordinates (negation-closed factor base has size 2N)
    # We count pairs of x-coordinates (i <= j) such that F[i] + F[j] ≡ R (mod p)
    counts = {}
    n = len(F)
    for i in range(n):
        for j in range(i, n):
            R = (F[i] + F[j]) % p
            if R != 0:  # exclude the identity
                counts[R] = counts.get(R, 0) + 1
    return counts

def check_negation_symmetry(u2_counts, p):
    """Check if U_2(-R) = U_2(R) for all R."""
    for R in u2_counts:
        neg_R = (-R) % p
        if neg_R in u2_counts:
            if u2_counts[R] != u2_counts[neg_R]:
                return False
    return True

def check_conservation(u2_counts, p, N):
    """Check if sum of U_2(R) over all R equals 2N^2."""
    total = sum(u2_counts.values())
    expected = 2 * N * N
    return total == expected, total, expected

def compute_coverage(u2_counts, r):
    """Compute m=2 coverage fraction rho_2 = |{R : U_2(R) >= 1}| / (r - 1)."""
    covered = sum(1 for R in u2_counts if u2_counts[R] >= 1)
    rho = covered / (r - 1) if r > 1 else 0
    return rho

def poission_baseline(lambda_param):
    """Compute Poisson baseline 1 - e^(-lambda)."""
    return 1 - math.exp(-lambda_param)

def main():
    # Generate prime-order curves
    curves = generate_prime_order_curves(1009, 10007, 6)
    print(f"Generated {len(curves)} prime-order curves:")
    for i, (p, a, b, r) in enumerate(curves):
        print(f"  Curve {i+1}: p={p}, a={a}, b={b}, r={r}")
    
    # For each curve, compute factor bases and coverage
    K = 30  # number of random factor bases
    results = []
    
    for idx, (p, a, b, r) in enumerate(curves):
        print(f"\nCurve {idx+1}: p={p}, r={r}")
        curve_results = []
        
        for N in [math.isqrt(r // 2), math.isqrt(r)]:
            print(f"  N = {N} (2N = {2*N})")
            
            # Build factor bases
            F_int = build_factor_base_interval(p, N)
            F_sq = build_factor_base_square_x(p, N)
            F_rands = [build_random_factor_base(p, N) for _ in range(K)]
            
            # For each factor base, compute U_2 counts, check symmetry/conservation, compute coverage
            fb_results = {}
            
            for fname, F in [("interval", F_int), ("square-x", F_sq)] + [("random", Fr) for Fr in F_rands]:
                u2_counts = compute_u2_counts(F, p)
                
                neg_symmetric = check_negation_symmetry(u2_counts, p)
                conservation_holds, cons_total, cons_expected = check_conservation(u2_counts, p, N)
                rho = compute_coverage(u2_counts, r)
                
                # Poisson parameter
                lambda_param = 2 * N * N / (r - 1) if r > 1 else 0
                poisson_base = poission_baseline(lambda_param)
                rel_deviation = abs(rho - poisson_base) / poisson_base if poisson_base != 0 else None
                
                fb_results[fname] = {
                    "u2_counts": dict(sorted(u2_counts.items())),
                    "neg_symmetric": neg_symmetric,
                    "conservation_holds": conservation_holds,
                    "conservation_total": cons_total,
                    "conservation_expected": cons_expected,
                    "coverage_rho": rho,
                    "lambda": lambda_param,
                    "poisson_base": poisson_base,
                    "relative_deviation": rel_deviation
                }
            
            # Also check the random control statistics
            rand_rhos = [fb_results[frname]["coverage_rho"] for frname in ["random"] * K]
            rho_rand_mean = sum(rand_rhos) / K
            rho_rand_std = math.sqrt(sum((x - rho_rand_mean) ** 2 for x in rand_rhos) / K)
            
            # Check if interval and square-x are within |z| <= 3.0 of the random mean
            z_int = (fb_results["interval"]["coverage_rho"] - rho_rand_mean) / rho_rand_std if rho_rand_std != 0 else 0
            z_sq = (fb_results["square-x"]["coverage_rho"] - rho_rand_mean) / rho_rand_std if rho_rand_std != 0 else 0
            
            print(f"    N={N}: interval z-score={z_int:.3f}, square-x z-score={z_sq:.3f}")
            print(f"    N={N}: interval rho={fb_results['interval']['coverage_rho']:.4f}, "
                  f"square-x rho={fb_results['square-x']['coverage_rho']:.4f}, "
                  f"random mean={rho_rand_mean:.4f}, std={rho_rand_std:.4f}")
            
            curve_results.append({
                "N": N,
                "fb_results": fb_results,
                "z_int": z_int,
                "z_sq": z_sq,
                "rho_rand_mean": rho_rand_mean,
                "rho_rand_std": rho_rand_std
            }
        )
        
        results.append(curve_results)
    
    # Overall verdict
    # Check if interval/square-x are within |z| <= 3.0 of random mean in >= 90% of cells
    # And if relative deviation from Poisson baseline is at most 0.05
    total_cells = len(curves) * 2 * 3  # 2 N-values * 3 factor bases
    passing_cells = 0
    
    for curve_results in results:
        for cr in curve_results:
            for fb_name in ["interval", "square-x"]:
                z = cr["z_int"] if fb_name == "interval" else cr["z_sq"]
                if abs(z) <= 3.0:
                    passing_cells += 1
    
    passing_fraction = passing_cells / total_cells if total_cells > 0 else 0
    print(f"\nPassing cells: {passing_cells}/{total_cells} = {passing_fraction:.3f}")
    
    # Check relative deviation from Poisson baseline
    dev_passing = 0
    for curve_results in results:
        for cr in curve_results:
            for fb_name in ["interval", "square-x"]:
                rd = cr["fb_results"][fb_name]["relative_deviation"]
                if rd is not None and abs(rd) <= 0.05:
                    dev_passing += 1
    
    dev_fraction = dev_passing / total_cells if total_cells > 0 else 0
    print(f"Relative deviation passing cells: {dev_passing}/{total_cells} = {dev_fraction:.3f}")
    
    # Verdict
    if passing_fraction >= 0.9 and dev_fraction >= 0.9:
        verdict = "supports"
        print("Verdict: supports (hypothesis confirmed)")
    elif passing_fraction < 0.9 or dev_fraction < 0.9:
        verdict = "refutes"
        print("Verdict: refutes (hypothesis contradicted)")
    else:
        verdict = "inconclusive"
        print("Verdict: inconclusive")
    
    # Save results to JSON
    output = {
        "curves": len(curves),
        "results": results,
        "passing_fraction": passing_fraction,
        "dev_fraction": dev_fraction,
        "verdict": verdict
    }
    with open("T-10227_results.json", "w") as f:
        json.dump(output, f, indent=2)
    print(f"\nResults saved to T-10227_results.json")
    print(f"Verdict: {verdict}")

if __name__ == "__main__":
    main()