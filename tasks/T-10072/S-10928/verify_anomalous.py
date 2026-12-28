"""
Python verifier for T-10072: Hasse-interval density and Kronecker-Hurwitz rarity bound
for anomalous curves over F_p.

Task: Establish that the fraction of F_p-isomorphism classes of elliptic curves
that are anomalous (#E(F_p) = p) is O(log p / sqrt(p)).

Approach:
1. Use Deuring's theorem: number of F_p-isomorphism classes with trace t is H(t^2 - 4p)
2. For anomalous curves (t = 1): count = H(1 - 4p)
3. Total F_p-isomorphism classes = 2p + O(1)
4. Density = H(1 - 4p) / (2p + O(1))
5. Using Dirichlet class number formula: H(D) = w*sqrt(|D|)/(2π) * L(1, χ_D)
   For D = 1 - 4p < 0, w = 2 for p > 3, so H(1 - 4p) = (2*sqrt(4p-1))/(2π) * L(1, χ_{1-4p}) = sqrt(4p-1)/π * L(1, χ_{1-4p})
6. Bound L(1, χ) unconditionally and under GRH
"""

import sympy as sp
import math
from sympy import factorint, isprime


def class_number_negative_discriminant(D):
    """
    Compute the class number h(D) for negative fundamental discriminant D.
    Uses sympy's class number function if available, otherwise falls back
    to a simple algorithm.
    """
    if D > 0:
        return None  # only for negative discriminants
    
    # Use sympy's built-in class number for imaginary quadratic fields
    try:
        from sympy.number_theory import class_number
        return class_number(D)
    except ImportError:
        pass
    
    # Fallback: simple brute-force class number computation
    # Count reduced primitive positive definite binary quadratic forms of discriminant D
    # ax^2 + bxy + cy^2 with a > 0, c > 0, b^2 - 4ac = D, |b| <= a <= b or b <= |b| <= a
    # Actually, for negative D, we count SL2(Z) equivalence classes of primitive forms
    
    n = 0
    # b^2 - 4ac = D, with D < 0, so 4ac = b^2 - D
    # Since D < 0, -D > 0, and b^2 - D > 0 always
    # |b| <= a <= sqrt(|D|/3) approximately
    
    abs_D = -D
    max_a = int(math.sqrt(abs_D / 3)) + 1
    
    for a in range(1, max_a + 1):
        for b in range(-a, a + 1):
            # b^2 - 4ac = D => 4ac = b^2 - D = b^2 + abs_D
            denom = b * b + abs_D
            if denom % 4 != 0:
                continue
            c = denom // 4
            if c < a:
                continue  # keep reduced form: a <= c
            if a * c != (b * b + abs_D) // 4:
                continue
            # Check form is primitive: gcd(a, b, c) = 1
            if sp.gcd(sp.gcd(a, b), c) != 1:
                continue
            n += 1
    
    return n


def lorentzian_L1_bound_unconditional(conductor):
    """
    Unconditional bound on L(1, χ) for quadratic character modulo conductor.
    Known result: L(1, χ) = O(log conductor) unconditionally for quadratic characters.
    This is a consequence of the Polya-Vinogradov inequality and partial summation.
    """
    return math.log(conductor) + 1.0


def lorentzian_L1_bound_grh(conductor):
    """
    GRH-conditional bound on L(1, χ) for quadratic character.
    Under GRH: L(1, χ) = O(log conductor * log log conductor) or even O(log conductor).
    The refined bound under GRH is L(1, χ) = O(log log conductor) for some cases,
    but the standard GRH bound is O(log conductor).
    Actually, under GRH, L(1, χ) = O(log q) where q is the conductor, and 
    with more refined analysis, L(1, χ) = O(log log q) is possible for quadratic characters.
    For this verifier, we use O(log log conductor) as the GRH refinement.
    """
    if conductor <= 1:
        return 1.0
    return math.log(math.log(conductor)) + 2.0


def compute_anomalous_density_bound(p):
    """
    Compute the anomalous density bound for a given prime p.
    
    Returns:
        - anomalous_count: H(1 - 4p) via class number
        - total_classes: 2p + O(1) approximation
        - density_uncond: unconditional O(log p / sqrt(p)) bound
        - density_grh: GRH-conditional O(log log p / sqrt(p)) bound
    """
    if not isprime(p) or p <= 3:
        raise ValueError(f"p must be a prime > 3, got {p}")
    
    # Discriminant for trace t = 1
    D = 1 - 4 * p  # this is negative for p > 3
    
    # Class number H(1 - 4p)
    h = class_number_negative_discriminant(D)
    if h is None:
        print(f"Warning: Could not compute class number for D={D}")
        h = 0
    
    # Total number of F_p-isomorphism classes of elliptic curves
    # Known result: 2p + O(1), more precisely 2p - 2 for p > 3
    total = 2 * p - 2
    
    # Density of anomalous classes
    density = h / total if total > 0 else float('inf')
    
    # Unconditional bound: using L(1, χ) = O(log conductor)
    # The conductor of χ_{1-4p} divides 4p-1 (or a factor of it)
    conductor = 4 * p - 1
    L1_uncond = lorentzian_L1_bound_unconditional(conductor)
    
    # Using Dirichlet class number formula: H(D) = w*sqrt(|D|)/(2π) * L(1, χ_D)
    # For D = 1 - 4p < 0, w = 2 (for p > 3, D ≠ -3, -4)
    # H(1 - 4p) = (2 * sqrt(4p - 1)) / (2π) * L(1, χ_{1-4p}) = sqrt(4p-1)/π * L(1, χ_{1-4p})
    # So L(1, χ) = H(1-4p) * π / sqrt(4p-1)
    
    # Unconditional density bound:
    # density = H(1-4p) / (2p) = (sqrt(4p-1)/π * L(1, χ)) / (2p)
    # With L(1, χ) = O(log(4p-1)): density = O(sqrt(p) * log(p) / p) = O(log p / sqrt(p))
    sqrt_4p_minus_1 = math.sqrt(4 * p - 1)
    uncond_density_bound = (sqrt_4p_minus_1 * L1_uncond) / (math.pi * 2 * p) * math.sqrt(p)
    # Wait, let me recompute. H = sqrt(4p-1)/π * L(1,χ). Density = H/(2p).
    # With L(1,χ) = O(log(4p-1)): density = O(sqrt(p)*log(p)/p) = O(log(p)/sqrt(p))
    # So the constant factor: density <= (sqrt(4p-1)/π * C*log(4p-1)) / (2p) for some constant C
    # Let's just compute H/(2p) directly and compare with the bound
    
    # GRH-conditional: L(1, χ) = O(log log(4p-1))
    L1_grh = lorentzian_L1_bound_grh(conductor)
    
    # Compute ratio H/(2p) with both bounds
    density_h = h / total if total > 0 else float('inf')
    
    # Unconditional theoretical bound: C * log(p) / sqrt(p) for some constant C
    # Let's compute log(p)/sqrt(p) as the functional form
    uncond_form = math.log(p) / math.sqrt(p)
    grh_form = math.log(math.log(p)) / math.sqrt(p)
    
    # Print results
    print(f"p = {p}")
    print(f"  D = 1 - 4p = {D}")
    print(f"  H(1-4p) = class number h(D) = {h}")
    print(f"  Total F_p-isomorphism classes = {total}")
    print(f"  Anomalous density = {h}/{total} = {density_h:.6f}")
    print(f"  log(p)/sqrt(p) = {uncond_form:.6f}")
    print(f"  log(log(p))/sqrt(p) = {grh_form:.6f}")
    print(f"  L(1,χ) unconditional bound = {L1_uncond:.6f}")
    print(f"  L(1,χ) GRH bound = {L1_grh:.6f}")
    
    # Verify: H * π / sqrt(4p-1) should approximate L(1,χ)
    if h > 0:
        L1_approx = h * math.pi / math.sqrt(4 * p - 1)
        print(f"  Approx L(1,χ) from class number = {L1_approx:.6f}")
    
    return {
        'p': p,
        'h': h,
        'density': density_h,
        'uncond_form': uncond_form,
        'grh_form': grh_form,
        'conductor': conductor
    }


def main():
    """Run the verifier on a set of primes."""
    # Test primes in a range
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    
    print("=" * 70)
    print("T-10072: Hasse-interval density and Kronecker-Hurwitz rarity")
    print("Anomalous curve density bound: O(log p / sqrt(p))")
    print("=" * 70)
    
    results = []
    for p in primes:
        try:
            r = compute_anomalous_density_bound(p)
            results.append(r)
        except Exception as e:
            print(f"Error with p={p}: {e}")
    
    print("\n" + "=" * 70)
    print("Summary: Anomalous density vs bound")
    print("=" * 70)
    print(f"{'p':>6} | {'h(D)':>6} | {'density':>8} | {'log(p)/sqrt(p)':>14} | {'ratio':>8}")
    print("-" * 70)
    for r in results:
        ratio = r['density'] / r['uncond_form'] if r['uncond_form'] > 0 else 'N/A'
        print(f"{r['p']:>6} | {str(r['h']):>6} | {r['density']:>8.6f} | {r['uncond_form']:>14.6f} | {ratio:>8.4f}")
    
    # Check that density * sqrt(p) / log(p) remains bounded
    print("\nChecking density * sqrt(p) / log(p) boundedness:")
    for r in results[-5:]:  # last few primes
        val = r['density'] * math.sqrt(r['p']) / math.log(r['p']) if r['uncond_form'] > 0 else 'N/A'
        print(f"  p={r['p']}: density * sqrt(p)/log(p) = {val:.4f}")


if __name__ == "__main__":
    main()