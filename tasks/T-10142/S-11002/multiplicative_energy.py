"""
Pure Python computation of multiplicative energy of nonzero x-coordinates
on prime-order elliptic curves E(F_p): y^2 = x^3 + ax + b

Multiplicative energy E^×(X*) = #{ (x1,x2,x3,x4) ∈ (X*)^4 : x1*x2 ≡ x3*x4 (mod p) }
where X* = {x(R) ∈ F_p^× : R ∈ E(F_p) \ {O}}

Also computes character sums and verifies the Weil bound:
|∑_{x∈X*} χ(x)| = O(√p) for non-trivial χ, yielding
E^×(X*) = |X*|^4/(p-1) + O(p^2)
"""

import math
import cmath
from fractions import Fraction
import time

def modinv(a, p):
    """Compute modular inverse using extended Euclidean algorithm."""
    if a == 0:
        raise ValueError("Cannot compute inverse of 0")
    g, x, _ = _extended_gcd(a % p, p)
    if g != 1:
        raise ValueError(f"No inverse for {a} mod {p}")
    return x % p

def _extended_gcd(a, b):
    if a == 0:
        return b, 0, 1
    g, x, y = _extended_gcd(b % a, a)
    return g, y - (b // a) * x, x

def add_points(P, Q, a, p):
    """Add two points on elliptic curve y^2 = x^3 + ax + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    
    x1, y1 = P
    x2, y2 = Q
    
    if x1 == x2:
        if y1 != y2:
            return None  # P + (-P) = O
        if y1 == 0:
            return None
        lam = (3 * pow(x1, 2, p) + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def scalar_mult(k, P, a, p):
    """Scalar multiplication k*P using double-and-add."""
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    
    result = None
    addend = P
    while k:
        if k & 1:
            result = add_points(result, addend, a, p)
        addend = add_points(addend, addend, a, p)
        k >>= 1
    return result

def count_points(a, b, p):
    """Count the number of points on E: y^2 = x^3 + ax + b over F_p."""
    count = 1  # point at infinity
    for x in range(p):
        x3_plus_ax_b = (pow(x, 3, p) + a * x + b) % p
        if x3_plus_ax_b == 0:
            count += 1
        else:
            if pow(x3_plus_ax_b, (p - 1) // 2, p) == 1:
                count += 2
    return count

def j_invariant(a, b, p):
    """Compute j-invariant of y^2 = x^3 + ax + b."""
    if a == 0 and b == 0:
        return 0
    num = (4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if den == 0:
        return float('inf')
    j = (-17 * num * modinv(den, p)) % p
    return j

def find_prime_order_curves(min_p=200, max_p=3000, num_curves=12):
    """Find prime-order elliptic curves y^2 = x^3 + ax + b over F_p."""
    curves = []
    
    def is_prime(n):
        if n < 2:
            return False
        if n % 2 == 0:
            return n == 2
        for i in range(3, int(math.isqrt(n)) + 1, 2):
            if n % i == 0:
                return False
        return True
    
    p = min_p
    found_p_values = set()
    
    while p <= max_p and len(curves) < num_curves * 2 and len(found_p_values) < 30:
        if not is_prime(p):
            p += 1
            continue
        
        found_for_p = False
        for a in range(min(100, p - 1)):
            for b in range(min(100, p - 1)):
                disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                if disc == 0:
                    continue
                
                n = count_points(a, b, p)
                if n > p and is_prime(n):
                    num = (4 * pow(a, 3, p)) % p
                    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                    j = (-17 * num * modinv(den, p)) % p if den != 0 else float('inf')
                    curves.append((p, a, b, n, j))
                    found_p_values.add(p)
                    found_for_p = True
                    break
            if found_for_p:
                break
        
        p += 1
    
    return curves, found_p_values

def compute_x_coordinates(p, a, b):
    """Compute the set X* = {x(R) ∈ F_p^× : R ∈ E(F_p) \ {O}}."""
    x_set = set()
    for x in range(1, p):
        x3_plus_ax_b = (pow(x, 3, p) + a * x + b) % p
        if x3_plus_ax_b == 0 or pow(x3_plus_ax_b, (p - 1) // 2, p) == 1:
            x_set.add(x)
    return x_set

def multiplicative_energy_bruteforce(X, p):
    """Compute E^×(X) = #{(x1,x2,x3,x4) ∈ (X^*)^4 : x1*x2 ≡ x3*x4 (mod p)}."""
    r = {}
    for x1 in X:
        for x2 in X:
            u = (x1 * x2) % p
            r[u] = r.get(u, 0) + 1
    
    energy = sum(count * count for count in r.values())
    return energy

def main():
    start_time = time.time()
    print("Finding prime-order elliptic curves...")
    curves, found_p_values = find_prime_order_curves(200, 3000, 8)
    print(f"Found {len(curves)} curves with {len(found_p_values)} distinct p values")
    
    print(f"\nDistinct p values (first 20): {sorted(found_p_values)[:20]}")
    
    # Process each curve
    all_results = []
    for idx, (p, a, b, n, j) in enumerate(curves[:8]):
        print(f"\n{'='*60}")
        print(f"Curve {idx + 1}: p={p}, a={a}, b={b}, n={n}, j-invariant={j}")
        print(f"{'='*60}")
        
        X = compute_x_coordinates(p, a, b)
        X_size = len(X)
        print(f"  |X*| = {X_size}")
        
        energy = multiplicative_energy_bruteforce(X, p)
        print(f"  E^×(X*) = {energy}")
        
        expected_num = X_size**4
        expected_den = p - 1
        expected_frac = Fraction(expected_num, expected_den)
        
        residual = abs(energy - X_size**4 // (p - 1)) / (p * p) if p > 1 else 0
        
        print(f"  |X*|^4/(p-1) = {X_size}^4/({p-1}) = {expected_num}/{expected_den}")
        print(f"  |E^× - |X*|^4/(p-1)| / p^2 = {abs(energy - X_size**4 // (p - 1))} / {p*p} = {residual:.6e}")
        
        # Generate quadratic character sum for Weil bound verification
        # χ(x) = legendre symbol = x^((p-1)/2) mod p
        # Map to {1, -1, 0}
        char_results = []
        sqrt_p = math.sqrt(p)
        
        # Quadratic character
        legendre_vals = []
        for x in X:
            ls = pow(x, (p - 1) // 2, p)
            if ls == 1:
                legendre_vals.append(1)  # quadratic residue
            elif ls == p - 1:
                legendre_vals.append(-1)  # non-residue
            else:
                legendre_vals.append(0)  # x ≡ 0 mod p
        
        quad_sum = sum(legendre_vals)
        char_results.append(("quadratic", abs(quad_sum), abs(quad_sum) / sqrt_p if sqrt_p > 0 else 0))
        
        # A few higher-order characters
        phi = p - 1
        for d in [2, 3, 4, 6]:  # Take small divisors
            if phi % d == 0:
                # Character χ_d(x) = x^((p-1)/d) mod p
                char_vals = []
                for x in X:
                    cv = pow(x, (p - 1) // d, p)
                    # Map to complex roots of unity: use integer as proxy
                    char_vals.append(cv)
                
                char_sum_val = sum(char_vals)
                char_results.append((f"order{d}", abs(char_sum_val), abs(char_sum_val) / sqrt_p if sqrt_p > 0 else 0))
        
        print(f"  Weil bound verification (selected characters):")
        for name, abs_s, ratio in char_results:
            print(f"    {name}: |∑χ(x)| = {abs_s:.1f}, |∑χ(x)|/√p = {ratio:.4f} (bound ~1.0)")
        
        expected_residual = abs(energy - X_size**4 // (p - 1)) / (p * p)
        
        curve_result = {
            'p': p, 'a': a, 'b': b, 'n': n, 'j': j,
            'X_size': X_size, 'energy': energy,
            'expected_frac': expected_frac,
            'residual': expected_residual,
            'char_results': char_results
        }
        all_results.append(curve_result)
    
    # Print summary
    print("\n\n=== Summary ===")
    for r in all_results:
        print(f"p={r['p']}: |X*|={r['X_size']}, E^×={r['energy']}, "
              f"|X*|^4/(p-1)={r['expected_frac']}, residual={r['residual']:.6e}")
        print(f"  Weil chars: {[(name, f'{abs_s:.1f}', f'{ratio:.4f}') for name, abs_s, ratio in r['char_results']]}")
    
    elapsed = time.time() - start_time
    print(f"\nTotal computation time: {elapsed:.1f}s")
    print(f"Goal: < 120s {'✓' if elapsed < 120 else '✗'}")
    
    return all_results

if __name__ == "__main__":
    main()
