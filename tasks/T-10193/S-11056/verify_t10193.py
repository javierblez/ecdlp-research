"""T-10193: Sumset X+X and product-set X*X full-field coverage verification.

Self-contained pure-Python verification across prime-order elliptic curves.
Verifies:
1. |X + X| = p (full additive coverage of F_p)
2. |X* · X*| = p - 1 (full multiplicative coverage of F_p^×)
3. min_s r_{X+X}(s) > 0 (every element has at least one representation as sum of two x-coordinates)
4. Cauchy-Davenport: when |X| > p/2 (i.e. t < 0, r > p+1), |X+X| = p unconditionally
"""

import sys
import sympy as sp


def count_points_and_x_coords(p, a, b):
    """Count points on E: y^2 = x^3 + ax + b over F_p and build X set."""
    X = set()
    point_count = 1  # point at infinity O

    for x in range(p):
        rhs = (x**3 + a*x + b) % p
        if rhs == 0:
            X.add(x)
            point_count += 1
        else:
            # Legendre symbol: pow(rhs, (p-1)//2, p) gives 1 if residue, p-1 if non-residue
            if pow(rhs, (p-1)//2, p) == 1:
                X.add(x)
                point_count += 2

    return point_count, X


def verify_curve(p, a, b):
    """Verify properties for a single prime-order curve."""
    order, X = count_points_and_x_coords(p, a, b)

    if not sp.isprime(order):
        return None  # Not a prime-order curve

    X_list = sorted(X)
    X_star = [x for x in X_list if x != 0]

    # Compute X + X and representation counts
    sumset = set()
    repr_counts = {s: 0 for s in range(p)}  # r_{X+X}(s) for all s ∈ F_p
    for x1 in X_list:
        for x2 in X_list:
            s = (x1 + x2) % p
            sumset.add(s)
            repr_counts[s] += 1

    # Compute X* · X* and representation counts
    prodset = set()
    repr_counts_prod = {s: 0 for s in range(1, p)}  # r_{X*·X*}(u) for all u ∈ F_p^×
    for x1 in X_star:
        for x2 in X_star:
            s = (x1 * x2) % p
            prodset.add(s)
            repr_counts_prod[s] += 1

    # Frobenius trace
    t = p + 1 - order

    # Cauchy-Davenport check: if |X| > p/2, then |X+X| = p unconditionally
    cdp_bound = min(p, 2 * len(X) - 1)
    cdp_ok = (cdp_bound == p)

    # Results
    results = {
        'p': p,
        'a': a,
        'b': b,
        '|X|': len(X),
        'order': order,
        'trace_t': t,
        't_sign': 'negative' if t < 0 else 'positive' if t > 0 else 'zero',
        '|X+X|': len(sumset),
        '|X+X|==p': len(sumset) == p,
        '|X*·X*|': len(prodset),
        '|X*·X*|==p-1': len(prodset) == p - 1,
        'min_r_X+X': min(repr_counts.values()),
        'min_r>0': min(repr_counts.values()) > 0,
        'cdp_bound': cdp_bound,
        'cdp_ok': cdp_ok,
        '|X| > p/2': len(X) > p / 2,
    }

    return results


def main():
    """Main verification routine."""
    print("=" * 70)
    print("T-10193: Sumset X+X and product-set X*X verification")
    print("=" * 70)

    # Search for prime-order curves across p ∈ [50, 200]
    print("\nSearching for prime-order elliptic curves...")
    p_values = [p for p in range(50, 201) if sp.isprime(p)]

    found_curves = []
    curve_idx = 0

    for p in p_values:
        if curve_idx >= 20:
            break
        for a in range(-10, 11):
            for b in range(-10, 11):
                if b % p == 0:
                    continue
                # Check non-singular: 4a^3 + 27b^2 != 0 (mod p)
                disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                if disc == 0:
                    continue

                res = verify_curve(p, a, b)
                if res is not None:
                    found_curves.append(res)
                    curve_idx += 1
                    if curve_idx >= 20:
                        break
            if curve_idx >= 20:
                break

    # Print summary
    print(f"\nFound {len(found_curves)} valid prime-order curves:")
    print()

    # Separate by trace sign
    t_neg = [c for c in found_curves if c['trace_t'] < 0]
    t_pos = [c for c in found_curves if c['trace_t'] > 0]

    print(f"Curves with negative trace (t < 0, r > p+1): {len(t_neg)}")
    print(f"Curves with positive trace (t > 0, r < p+1): {len(t_pos)}")
    print()

    # Verify Cauchy-Davenport for t < 0 curves
    print("Cauchy-Davenport verification (t < 0 => |X| > p/2 => |X+X| = p):")
    for c in t_neg:
        cdp_check = c['|X|'] > c['p'] / 2
        print(f"  p={c['p']:3d}, |X|={c['|X|']:2d}, p/2={c['p']/2:6.1f}, |X|>p/2: {cdp_check}, |X+X|=p: {c['|X+X|==p']}")

    print()

    # Print all curve results
    for i, c in enumerate(found_curves):
        print(f"Curve {i+1}: p={c['p']:3d}, a={c['a']:3d}, b={c['b']:3d}")
        print(f"  |X|={c['|X|']:2d}, order={c['order']:3d}, t={c['trace_t']:3d}({c['t_sign']})")
        print(f"  |X+X|={c['|X+X|']:3d} (==p: {c['|X+X|==p']}), |X*·X*|={c['|X*·X*|']:3d} (==p-1: {c['|X*·X*|==p-1']})")
        print(f"  min_r_X+X={c['min_r_X+X']:2d} (>0: {c['min_r>0']}), |X|>p/2: {c['|X| > p/2']}")
        print()

    # Summary statistics
    all_xplusx_ok = all(c['|X+X|==p'] for c in found_curves)
    all_prod_ok = all(c['|X*·X*|==p-1'] for c in found_curves)
    all_min_r_positive = all(c['min_r>0'] for c in found_curves)

    print("=" * 70)
    print("SUMMARY")
    print("=" * 70)
    print(f"Total curves: {len(found_curves)}")
    print(f"|X+X| = p for all curves: {all_xplusx_ok}")
    print(f"|X*·X*| = p-1 for all curves: {all_prod_ok}")
    print(f"min_r_X+X > 0 for all curves: {all_min_r_positive}")

    if all_xplusx_ok and all_min_r_positive:
        print("\n✓ KEY VERIFICATIONS PASSED")
        return 0
    else:
        print("\n✗ SOME VERIFICATIONS FAILED")
        return 1


if __name__ == "__main__":
    sys.exit(main())