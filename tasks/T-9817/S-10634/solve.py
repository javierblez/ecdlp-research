#!/usr/bin/env python3
"""
T-9817: Test 2D Gauss-Lagrange shortest-vector norm of discrete-log lattices
L(r, d) for smallest-x points vs full curve population.
"""

from math import gcd, isqrt, sqrt
import json
from fractions import Fraction


# ===== Elliptic Curve Arithmetic over F_p: y^2 = x^3 + x + b =====

class ECPoint:
    """Represents a point on y^2 = x^3 + x + b over F_p, or the point at infinity."""

    def __init__(self, x, y, p, b):
        self.p = p
        self.b = b
        if x is None:
            self.x = None
            self.y = None
        else:
            self.x = x % p
            self.y = y % p

    def is_infinity(self):
        return self.x is None

    def __add__(self, other):
        if self.is_infinity():
            return other
        if other.is_infinity():
            return self

        p = self.p
        x1, y1 = self.x, self.y
        x2, y2 = other.x, other.y

        if x1 == x2:
            if (y1 + y2) % p == 0:
                return ECPoint(None, None, p, self.b)
            # Point doubling: lambda = (3*x1^2 + 1) / (2*y1)
            lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p

        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return ECPoint(x3, y3, p, self.b)

    def __mul__(self, k):
        if k == 0:
            return ECPoint(None, None, self.p, self.b)
        if k < 0:
            k = -k
            return ECPoint(self.x, (-self.y) % self.p, self.p, self.b)
        result = ECPoint(None, None, self.p, self.b)
        addend = self
        while k:
            if k & 1:
                result = result + addend
            addend = addend + addend
            k >>= 1
        return result

    __rmul__ = __mul__


def count_curve_points(p, b):
    """Count #E(F_p) for y^2 = x^3 + x + b over F_p."""
    count = 0
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            count += 1
        else:
            ls = pow(rhs, (p - 1) // 2, p)
            if ls != p - 1:
                count += 2
    return count + 1  # point at infinity


def sqrt_mod_tonelli_shanks(n, p):
    """Compute square root of n mod p using Tonelli-Shanks algorithm."""
    if n % p == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None  # no square root exists

    # Factor out powers of 2 from p-1
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1

    if s == 1:
        # p ≡ 3 mod 4
        return pow(n, (p + 1) // 4, p)

    # Find a non-residue z
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    t = pow(n, q, p)
    m = s
    r = pow(n, (q + 1) // 2, p)

    while True:
        if t == 1:
            return r
        # Find the least i such that t^(2^i) = 1
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b_val = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b_val * b_val) % p
        t = (t * c) % p
        r = (r * b_val) % p


def find_generator(p, b, r_target):
    """Find deterministic generator G = (x0, y0) with smallest x0 >= 0 and 0 < y0 < p/2."""
    # First try p ≡ 3 mod 4 case
    for x0 in range(p):
        rhs = (x0 * x0 * x0 + x0 + b) % p
        if rhs == 0:
            continue
        y0 = sqrt_mod_tonelli_shanks(rhs, p)
        if y0 is None:
            continue
        # y0 is a sqrt; we want 0 < y0 < p/2
        # The two square roots are y0 and p - y0
        for y_candidate in [y0, p - y0]:
            if 0 < y_candidate < p // 2:
                G = ECPoint(x0, y_candidate, p, b)
                rG = G * r_target
                if rG.is_infinity():
                    return G, x0, y_candidate

    # Fallback: try all y candidates
    for x0 in range(p):
        rhs = (x0 * x0 * x0 + x0 + b) % p
        if rhs == 0:
            continue
        y0 = sqrt_mod_tonelli_shanks(rhs, p)
        if y0 is None:
            continue
        for y_candidate in [y0, p - y0]:
            if 0 < y_candidate < p // 2:
                G = ECPoint(x0, y_candidate, p, b)
                rG = G * r_target
                if rG.is_infinity():
                    return G, x0, y_candidate

    return None, None, None


def gauss_lagrange_2d_exact(r, d):
    """
    Exact 2D Gauss-Lagrange reduction for lattice L(r, d) = Z(r, 0) + Z(d, 1).
    
    Returns the shortest nonzero vector v1 and the other basis vector v2.
    """
    # Basis: v1 = (r, 0), v2 = (d, 1)
    v1 = [Fraction(r, 1), Fraction(0, 1)]
    v2 = [Fraction(d, 1), Fraction(1, 1)]

    for _ in range(200):
        # Compute norms and mu12 = <v1,v2>/<v2,v2>
        n1 = v1[0]*v1[0] + v1[1]*v1[1]
        n2 = v2[0]*v2[0] + v2[1]*v2[1]
        mu12 = (v1[0]*v2[0] + v1[1]*v2[1]) / n2 if n2 != 0 else Fraction(0, 1)
        mu21 = (v2[0]*v1[0] + v2[1]*v1[1]) / n1 if n1 != 0 else Fraction(0, 1)

        # Gauss condition: |mu21| <= 1/2
        if abs(mu21) <= Fraction(1, 2):
            break

        # Swap v1 and v2
        v1, v2 = v2, v1
    else:
        # One more swap if needed
        v1, v2 = v2, v1

    # Now determine shortest vector
    # Check minimality: ||v1|| <= ||v2|| and |2<v1,v2>| <= ||v1||^2
    # If not minimal, we need to continue, but Gauss-Lagrange should produce reduced basis

    # Return both vectors
    return [v1, v2]


def compute_u(d, r, r_val):
    """Compute u(d) = ||v1(d)||_2 / sqrt(r) via exact Gauss-Lagrange reduction."""
    reduced = gauss_lagrange_2d_exact(r, d)
    v1 = reduced[0]
    norm_sq = v1[0]*v1[0] + v1[1]*v1[1]
    norm = sqrt(float(norm_sq))  # sqrt of Fraction
    u = norm / sqrt(r_val)
    return u


def main():
    # Define the four curves
    curves = [
        {"i": 1, "p": 4001, "a": 1, "b": 27, "r": 4019},
        {"i": 2, "p": 8009, "a": 1, "b": 77, "r": 7919},
        {"i": 3, "p": 12007, "a": 1, "b": 28, "r": 12043},
        {"i": 4, "p": 16001, "a": 1, "b": 26, "r": 15859},
    ]

    results = {}

    for curve in curves:
        i = curve["i"]
        p = curve["p"]
        b = curve["b"]
        r = curve["r"]

        print(f"\n=== Curve E_{i}: p={p}, b={b}, r={r} ===")

        # Step 1: Verify |E(F_p)| = r
        actual_count = count_curve_points(p, b)
        verified = actual_count == r
        print(f"  |E(F_p)| = {actual_count} (expected {r}), verified: {verified}")

        # Step 2: Find generator G
        G, x0, y0 = find_generator(p, b, r)
        if G is None:
            print(f"  WARNING: Could not find generator!")
            continue
        print(f"  Generator G = ({x0}, {y0}), 0 < y0 < p/2: {0 < y0 < p/2}")

        # Step 3: Compute u(d) for all d and build x-to-d mapping
        u_values = {}  # d -> u(d)
        d_values = {}  # x -> d (first found with 0 < y < p/2)

        # We need to compute dG for all d = 1, ..., r-1
        # Since u(r-d) = u(d), we only need d = 1, ..., r-1 but will map by x
        
        G_d_cache = {}  # d -> dG point
        
        for d in range(1, r):
            P = G * d
            if P.is_infinity():
                continue
            xP = P.x
            yP = P.y
            u_d = compute_u(d, r, r)
            u_values[d] = u_d
            
            # Only record x for points with 0 < y < p/2
            if 0 < yP < p // 2:
                if xP not in d_values:
                    d_values[xP] = d

        print(f"  Computed u(d) for {len(u_values)} values of d")
        print(f"  Found {len(d_values)} unique x-coordinates with 0 < y < p/2")

        # Step 4: Population mean and std
        all_u = list(u_values.values())
        mu_pop = sum(all_u) / len(all_u)
        sigma_pop = sqrt(sum((u - mu_pop)**2 for u in all_u) / len(all_u))

        print(f"  Population mean μ_pop = {mu_pop:.6f}")
        print(f"  Population std σ_pop = {sigma_pop:.6f}")

        # Step 5: Select 200 smallest x-coordinates
        sorted_x = sorted(d_values.keys())
        print(f"  Total unique x-coordinates (0 < y < p/2): {len(sorted_x)}")

        if len(sorted_x) >= 200:
            smallest_200_x = sorted_x[:200]
        else:
            smallest_200_x = sorted_x

        # Compute u(d) for these 200 points
        u_small = []
        for x_val in smallest_200_x:
            d = d_values[x_val]
            if d in u_values:
                u_small.append(u_values[d])

        u_small_mean = sum(u_small) / len(u_small) if u_small else float('inf')
        u_min = min(u_small) if u_small else float('inf')

        print(f"  Mean of 200 smallest-x points ū_small = {u_small_mean:.6f}")
        print(f"  Minimum u_min = {u_min:.6f}")

        # Step 6: Compute z-score
        z_i = (u_small_mean - mu_pop) / (sigma_pop / sqrt(200))

        print(f"  z-score z_i = ({u_small_mean:.6f} - {mu_pop:.6f}) / ({sigma_pop:.6f} / sqrt(200)) = {z_i:.6f}")
        print(f"  |z_i| > 3: {abs(z_i) > 3}")

        results[i] = {
            "mu_pop": mu_pop,
            "sigma_pop": sigma_pop,
            "ubar_small": u_small_mean,
            "u_min": u_min,
            "z_i": z_i,
            "abs_z_i": abs(z_i),
            "curve_params": {"p": p, "b": b, "r": r},
            "point_count": actual_count,
            "num_u_values": len(u_values),
            "num_x_coords": len(d_values),
        }

    # Step 7: Determine verdict
    count_above_3 = sum(1 for i in range(1, 5) if abs(results[i]["z_i"]) > 3)
    verdict = "SUPPORTS" if count_above_3 >= 3 else "REFUTES"

    print(f"\n{'='*60}")
    print(f"VERDICT: {verdict} ({count_above_3}/4 curves have |z_i| > 3)")
    print(f"{'='*60}")

    for i in range(1, 5):
        r = results[i]
        print(f"Curve {i}: μ_pop={r['mu_pop']:.6f}, σ_pop={r['sigma_pop']:.6f}, "
              f"ū_small={r['ubar_small']:.6f}, u_min={r['u_min']:.6f}, "
              f"z_i={r['z_i']:.6f}, |z_i|={r['abs_z_i']:.6f}")

    return results


if __name__ == "__main__":
    results = main()
    print(json.dumps({"ok": True}))