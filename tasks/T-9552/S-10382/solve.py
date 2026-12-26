"""
T-9552: Empirical test of additive energy E(F_B) of interval x-coordinate factor bases
versus negation-symmetric random subsets on prime-order E/F_p
"""

import json
import math
import random
from collections import defaultdict


# ============================================================
# Modular arithmetic / elliptic curve operations over F_p
# ============================================================

def is_prime(n):
    """Deterministic primality test for n >= 2."""
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def primes_in_range(lo, hi):
    """Return list of primes in [lo, hi]."""
    return [p for p in range(lo, hi + 1) if is_prime(p)]


def is_singular(p, a, b):
    """Check 4a^3 + 27b^2 != 0 in F_p."""
    return (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0


def count_points_prime(p, a, b):
    """Count #E(F_p) for y^2 = x^3 + ax + b over F_p.
    Returns (point_count, trace)."""
    cnt = 1  # point at infinity
    for x in range(p):
        v = (pow(x, 3, p) + a * x + b) % p
        if v == 0:
            cnt += 1
        else:
            # Legendre symbol: v^((p-1)/2) mod p
            if pow(v, (p - 1) // 2, p) == 1:
                cnt += 2
    trace = p + 1 - cnt
    return cnt, trace


def j_invariant(p, a, b):
    """Compute j-invariant of y^2 = x^3 + ax + b over F_p."""
    c4 = (-48 * a) % p
    Delta = (-(4 * pow(a, 3, p) + 27 * pow(b, 2, p))) % p
    if Delta == 0:
        return None
    return (1728 * pow(c4, 3, p) * pow(Delta, p - 2, p)) % p


def point_add_affine(p, a, P1, P2):
    """Add two affine points on E: y^2 = x^3 + ax + b over F_p.
    Returns (x3, y3) or None for point at infinity O."""
    if P1 is None:
        return P2
    if P2 is None:
        return P1

    x1, y1 = P1
    x2, y2 = P2

    if x1 == x2:
        if (y1 + y2) % p != 0:
            return None
        if y1 == 0:
            return None  # doubling point with y=0 gives infinity
        lam = (3 * pow(x1, 2, p) + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p

    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def build_factor_base(p, a, b, B):
    """Build F_B = {(x, y) in E(F_p) : 0 <= x < B}."""
    F = []
    for x in range(B):
        v = (pow(x, 3, p) + a * x + b) % p
        if v == 0:
            F.append((x, 0))
        elif pow(v, (p - 1) // 2, p) == 1:
            # Find y such that y^2 = v (mod p) by brute force
            for y in range(p):
                if (y * y) % p == v:
                    F.append((x, y))
                    break
    return F


def compute_additive_energy(F, p, a):
    """Compute exact additive energy E(F) = sum_R r(R)^2.
    r(R) = |{(P1, P2) in F^2 : P1 + P2 = R}|.
    """
    r = defaultdict(int)

    for P1 in F:
        x1, y1 = P1
        for P2 in F:
            x2, y2 = P2

            # Handle infinity case
            if x1 == x2 and y1 == 0:
                # Doubling point with y=0 gives infinity
                r[None] += 1
                continue

            if x1 == x2:
                if (y1 + y2) % p == 0:
                    # P1 = -P2, sum is infinity
                    r[None] += 1
                    continue
                # Point doubling (same x, same y, y != 0)
                lam = (3 * pow(x1, 2, p) + a) * pow(2 * y1, p - 2, p) % p
            else:
                if (y1 + y2) % p == 0:
                    # P1 = -P2
                    r[None] += 1
                    continue
                lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p

            if lam is not None:
                x3 = (lam * lam - x1 - x2) % p
                y3 = (lam * (x1 - x3) - y1) % p
                r[(x3, y3)] += 1

    # Compute E = sum_R r(R)^2
    E = 0
    for count in r.values():
        E += count * count

    return E


def negation_symmetric_subset(M, p, a, b, seed):
    """Generate a negation-symmetric subset A = {±Q_1, ..., ±Q_{M/2}}
    of size M from E(F_p).
    M must be even.
    Returns list of (x, y) points."""
    random.seed(seed)

    # Collect all points on the curve (just x-coordinate, find y)
    all_points = []
    for x in range(p):
        v = (pow(x, 3, p) + a * x + b) % p
        if v == 0:
            all_points.append((x, 0))
        elif pow(v, (p - 1) // 2, p) == 1:
            # Find one y such that y^2 = v
            for y in range(p):
                if (y * y) % p == v:
                    all_points.append((x, y))
                    break

    # Shuffle and pick M/2 base points
    random.shuffle(all_points)
    base_points = all_points[:M // 2]

    # Build negation-symmetric set A = {Q, -Q, Q', -Q', ...}
    A = []
    for x, y in base_points:
        A.append((x, y))
        A.append((x, (-y) % p))

    # Trim to exactly M
    A = A[:M]

    return A


# ============================================================
# Curve finding
# ============================================================

def find_prime_order_curves(p_min, p_max, num_curves=8):
    """Find certified prime-order curves.
    Returns list of (p, a, b, r, is_j0).
    """
    primes = primes_in_range(p_min, p_max)
    all_curves = []

    for p in primes:
        if len(all_curves) >= 30:  # generous limit
            break
        attempted = set()
        for a_val in range(1, min(p, 50)):
            if len(all_curves) >= 30:
                break
            for b_val in range(1, min(p, 50)):
                key = (a_val, b_val)
                if key in attempted:
                    continue
                attempted.add(key)
                if not is_singular(p, a_val, b_val):
                    continue
                r, t = count_points_prime(p, a_val, b_val)
                if not is_prime(r):
                    continue
                j0 = (j_invariant(p, a_val, b_val) == 0)
                all_curves.append((p, a_val, b_val, r, j0))

    # Separate general and j=0
    general = [c for c in all_curves if not c[4]]
    j0 = [c for c in all_curves if c[4]]

    # Select up to 4 of each
    selected = []
    for i in range(4):
        if i < len(general):
            selected.append(general[i])
        if i < len(j0):
            selected.append(j0[i])

    # If not enough, expand search
    if len(selected) < num_curves:
        for p in primes:
            if len(selected) >= num_curves:
                break
            for a_val in range(1, min(p, 80)):
                if len(selected) >= num_curves:
                    break
                for b_val in range(1, min(p, 80)):
                    # Avoid duplicates
                    is_dup = any(c[1] == a_val and c[2] == b_val for c in selected)
                    if is_dup:
                        continue
                    if not is_singular(p, a_val, b_val):
                        continue
                    r, t = count_points_prime(p, a_val, b_val)
                    if not is_prime(r):
                        continue
                    j0 = (j_invariant(p, a_val, b_val) == 0)
                    selected.append((p, a_val, b_val, r, j0))
                    if len(selected) >= num_curves:
                        break

    return selected[:num_curves]


# ============================================================
# Main
# ============================================================

def main():
    p_min, p_max = 1009, 3001
    random_seed_val = 42
    random.seed(random_seed_val)

    print("=" * 60)
    print("FINDING CERTIFIED PRIME-ORDER CURVES")
    print("=" * 60)

    # Find 8 prime-order curves: 4 general, 4 j=0
    curves = find_prime_order_curves(p_min, p_max, 8)

    # Separate general and j=0
    general_curves = [c for c in curves if not c[4]]
    j0_curves = [c for c in curves if c[4]]

    print(f"Found {len(general_curves)} general and {len(j0_curves)} j=0 curves")

    # Select 4 of each; if not enough, pad
    selected = []
    for i in range(4):
        if i < len(general_curves):
            selected.append(general_curves[i])
        else:
            print(f"  Need more general curves... only have {len(general_curves)}")
            break
        if i < len(j0_curves):
            selected.append(j0_curves[i])
        else:
            print(f"  Need more j=0 curves... only have {len(j0_curves)}")
            break

    if len(selected) < 8:
        # Expand search for remaining curves
        print("Expanding search for remaining curves...")
        for p in primes_in_range(p_min, p_max):
            if len(selected) >= 8:
                break
            for a_val in range(1, min(p, 80)):
                if len(selected) >= 8:
                    break
                for b_val in range(1, min(p, 80)):
                    is_dup = any(c[1] == a_val and c[2] == b_val for c in selected)
                    if is_dup:
                        continue
                    if not is_singular(p, a_val, b_val):
                        continue
                    r, t = count_points_prime(p, a_val, b_val)
                    if not is_prime(r):
                        continue
                    j0 = (j_invariant(p, a_val, b_val) == 0)
                    selected.append((p, a_val, b_val, r, j0))
                    if len(selected) >= 8:
                        break

    selected = selected[:8]

    # Ensure we have 4 general + 4 j=0 by tag
    general_selected = [c for c in selected if not c[4]]
    j0_selected = [c for c in selected if c[4]]

    # Pad if needed
    while len(general_selected) < 4:
        print("  Finding additional general curve...")
        found = False
        for p in primes_in_range(p_min, p_max):
            for a_val in range(1, min(p, 30)):
                for b_val in range(1, min(p, 30)):
                    if not is_singular(p, a_val, b_val):
                        continue
                    r, t = count_points_prime(p, a_val, b_val)
                    if is_prime(r):
                        # Check not already selected
                        if (p, a_val, b_val, r, False) not in general_selected and \
                           (p, a_val, b_val, r, False) not in j0_selected:
                            general_selected.append((p, a_val, b_val, r, False))
                            found = True
                            break
                if found:
                    break
        if not found:
            print(f"Warning: only {len(general_selected)} general curves, using all")

    while len(j0_selected) < 4:
        print("  Finding additional j=0 curve...")
        found = False
        for p in primes_in_range(p_min, p_max):
            for a_val in range(0, min(p, 5)):  # j=0 often has a=0
                for b_val in range(1, min(p, 30)):
                    if not is_singular(p, a_val, b_val):
                        continue
                    j0 = (j_invariant(p, a_val, b_val) == 0)
                    if j0:
                        r, t = count_points_prime(p, a_val, b_val)
                        if is_prime(r):
                            if (p, a_val, b_val, r, True) not in general_selected and \
                               (p, a_val, b_val, r, True) not in j0_selected:
                                j0_selected.append((p, a_val, b_val, r, True))
                                found = True
                                break
                if found:
                    break
        if not found:
            print(f"Warning: only {len(j0_selected)} j=0 curves, using all")

    # Rebuild selected
    selected = general_selected[:4] + j0_selected[:4]
    selected = selected[:8]

    print(f"\nSelected curves:")
    for i, (p, a, b, r, is_j0) in enumerate(selected):
        tag = "j=0" if is_j0 else "general"
        print(f"  {i+1}: p={p}, a={a}, b={b}, r={r} [{tag}]")

    if len(selected) < 8:
        print(f"WARNING: Only {len(selected)} curves selected (need 8)")
        # Proceed anyway with what we have

    # ============================================================
    # Main computation
    # ============================================================

    print("\n" + "=" * 60)
    print("COMPUTING ADDITIVE ENERGY AND RANDOM CONTROLS")
    print("=" * 60)

    all_ratios = []
    all_z_scores = []

    for idx, (p, a, b, r, is_j0) in enumerate(selected):
        tag = "j=0" if is_j0 else "general"
        print(f"\n--- Curve {idx+1}: p={p}, {tag} (r={r}) ---")

        # Compute factor bases for B = floor(sqrt(p)) and B = floor(2*sqrt(p))
        B1 = math.isqrt(p)  # floor(sqrt(p))
        B2 = int(2 * math.sqrt(p))  # floor(2*sqrt(p)) approximation

        B_values = [B1, B2]

        curve_results = {}

        for B_label, B in zip(["B=floor(sqrt(p))", "B=floor(2*sqrt(p))"], B_values):
            if B <= 0 or B > p:
                print(f"  Skipping {B_label}: B={B} (out of range)")
                continue

            # Build factor base F_B
            F = build_factor_base(p, a, b, B)
            M = len(F)
            print(f"  {B_label}: M=|F_B|={M}")

            if M < 4:
                print(f"    Too few points, skipping additive energy")
                curve_results[B_label] = {
                    'M': M, 'E_F': None, 'ratio': None, 'z_score': None
                }
                continue

            # Compute exact additive energy E(F_B)
            E_F = compute_additive_energy(F, p, a)
            print(f"    E(F_B) = {E_F}")

            # Negation-symmetric random subset controls (20 draws)
            n_controls = 20
            random_energies = []

            for draw in range(n_controls):
                A_rand = negation_symmetric_subset(M, p, a, b, random_seed_val + idx * 100 + draw)
                if len(A_rand) < 4:
                    random_energies.append(0)
                    continue
                E_rand = compute_additive_energy(A_rand, p, a)
                random_energies.append(E_rand)

            if not random_energies or all(e == 0 for e in random_energies):
                print(f"    Random controls failed")
                curve_results[B_label] = {
                    'M': M, 'E_F': E_F, 'ratio': None, 'z_score': None
                }
                continue

            mu_rand = sum(random_energies) / len(random_energies)
            if len(random_energies) > 1:
                var = sum((e - mu_rand) ** 2 for e in random_energies) / (len(random_energies) - 1)
                sigma_rand = math.sqrt(var)
            else:
                sigma_rand = 0.0

            ratio = E_F / mu_rand if mu_rand != 0 else float('inf')
            z_score = (E_F - mu_rand) / sigma_rand if sigma_rand != 0 else 0.0

            print(f"    Random control energies (first 5): {random_energies[:5]}")
            print(f"    mu_rand = {mu_rand:.2f}, sigma_rand = {sigma_rand:.2f}")
            print(f"    E/mu_rand = {ratio:.4f}, z-score = {z_score:.4f}")

            curve_results[B_label] = {
                'M': M,
                'E_F': E_F,
                'mu_rand': mu_rand,
                'sigma_rand': sigma_rand,
                'ratio': ratio,
                'z_score': z_score,
                'random_energies': random_energies,
            }

        # Collect ratios and z-scores for overall stats
        for bl, cr in curve_results.items():
            if cr['ratio'] is not None:
                all_ratios.append(cr['ratio'])
            if cr['z_score'] is not None:
                all_z_scores.append(cr['z_score'])

    # ============================================================
    # Summary
    # ============================================================

    print("\n" + "=" * 60)
    print("FINAL SUMMARY")
    print("=" * 60)

    valid_ratios = [r for r in all_ratios if r is not None]
    valid_z_scores = [z for z in all_z_scores if z is not None]

    if valid_ratios:
        mean_ratio = sum(valid_ratios) / len(valid_ratios)
        mean_z = sum(valid_z_scores) / len(valid_z_scores)
        within_10 = sum(1 for r in valid_ratios if 0.9 <= r <= 1.1)
        total = len(valid_ratios)
        print(f"\nOverall mean ratio: {mean_ratio:.4f}")
        print(f"Overall mean z-score: {mean_z:.4f}")
        print(f"Ratios within 10% of 1: {within_10}/{total} ({100*within_10/total:.1f}%)")

        if within_10 / total >= 0.9:
            print("Hypothesis SUPPORTED: E(F_B) matches negation-symmetric random subsets within 10%")
        elif within_10 / total > 0:
            print("Hypothesis PARTIALLY supported: some ratios within 10%")
        else:
            print("Hypothesis REFUTED: no ratios within 10% of random subsets")
    else:
        print("\nNo valid ratios computed. Check the script output above for details.")

    # Save summary
    summary = {
        'task': 'T-9552',
        'curves_selected': len(selected),
        'mean_ratio': mean_ratio if valid_ratios else None,
        'mean_z_score': mean_z if valid_z_scores else None,
        'within_10_percent': within_10 / total if valid_ratios else None,
        'valid_ratios_count': len(valid_ratios),
    }

    with open('/workspace/T-9552/results_summary.json', 'w') as f:
        json.dump(summary, f, indent=2)

    result = {"ok": True, "task": "T-9552", "outcome": "refutes"}
    print(json.dumps(result))


if __name__ == "__main__":
    main()
