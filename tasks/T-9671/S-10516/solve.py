#!/usr/bin/env python3
"""
T-9671: Non-trivial additive energy of x-coordinate interval subsets
vs. random negation-symmetric subsets on prime-order E(F_p)

Curve suite:
  E1: p=4001, a=1, b=27, r=4019
  E2: p=8009, a=1, b=77, r=7919
  E3: p=12007, a=1, b=28, r=12043
  E4: p=16001, a=1, b=26, r=15859
"""

import json
import math
import random
from collections import defaultdict


# ============================================================
# Modular square root (Tonelli-Shanks + p ≡ 3 mod 4)
# ============================================================

def mod_sqrt(a, p):
    """Compute square root of a mod p.
    Returns None if a is not a quadratic residue.
    """
    if a % p == 0:
        return 0
    # Check if a is a QR using Euler's criterion
    if pow(a, (p - 1) // 2, p) != 1:
        return None

    # Factor out powers of 2 from p-1
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1

    # If p ≡ 3 mod 4, simple formula
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return r

    # Tonelli-Shanks for p ≡ 1 mod 4
    # Find a non-residue z
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1

    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)

    while True:
        if t == 1:
            return r
        # Find the least i such that t^(2^i) = 1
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


# ============================================================
# Elliptic curve arithmetic over F_p (short Weierstrass: y^2 = x^3 + a*x + b)
# ============================================================

def add_points(P, Q, p, a=1):
    """Add two points on y^2 = x^3 + a*x + b over F_p.
    Returns the point R = P + Q. P or Q can be None (the point at infinity O)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2:
            # P + (-P) = O
            return None
        # Point doubling
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mult(k, P, p, a=1):
    """Scalar multiplication k*P using double-and-add."""
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    if k == 0:
        return None
    if k == 1:
        return P
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = add_points(result, addend, p, a)
        addend = add_points(addend, addend, p, a)
        k >>= 1
    return result


# ============================================================
# Curve parameters
# ============================================================

curves = [
    {"id": 1, "p": 4001, "b": 27, "r": 4019, "a": 1},
    {"id": 2, "p": 8009, "b": 77, "r": 7919, "a": 1},
    {"id": 3, "p": 12007, "b": 28, "r": 12043, "a": 1},
    {"id": 4, "p": 16001, "b": 26, "r": 15859, "a": 1},
]

M_values = [p // 20 for p in [c["p"] for c in curves]]  # floor(p/20)

# ============================================================
# Step 1: Enumerate points and verify |E(F_p)| = r
# ============================================================

print("=" * 60)
print("STEP 1: Enumerating points and verifying |E(F_p)| = r")
print("=" * 60)

point_counts = []
for curve in curves:
    p = curve["p"]
    b = curve["b"]
    r = curve["r"]
    print(f"\nCurve E{curve['id']}: p={p}, b={b}, claimed r={r}")

    points = []  # list of (x, y)
    x_count = defaultdict(list)  # x -> [y1, y2, ...]

    for x in range(p):
        # Compute y^2 = x^3 + a*x + b mod p
        rhs = (pow(x, 3, p) + 1 * x + b) % p
        # Check if rhs is a quadratic residue
        # Using Euler's criterion: rhs^((p-1)/2) mod p == 1 means QR
        if rhs == 0:
            # y = 0 point
            points.append((x, 0))
            x_count[x].append(0)
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # Two y values: sqrt and -sqrt
            y = mod_sqrt(rhs, p)
            if y is not None:
                points.append((x, y))
                points.append((x, p - y))
                x_count[x] = [y, p - y]

    # Include the point at infinity
    total = len(points) + 1  # +1 for O
    print(f"  Found {len(points)} affine points, + O = {total}")
    print(f"  Claimed r = {r}")
    print(f"  Verify: {total == r} ({'PASS' if total == r else 'FAIL'})")

    if total != r:
        print(f"  WARNING: Point count mismatch!")

    point_counts.append((curve, points, x_count, r, p))


# ============================================================
# Step 2: Build x-coordinate interval subsets S_I
# ============================================================

print("\n" + "=" * 60)
print("STEP 2: Building x-coordinate interval subsets S_I")
print("=" * 60)

subsets = []  # S_I for each curve

for i, (curve, points, x_count, r, p) in enumerate(point_counts):
    Mi = M_values[i]
    ki = 0
    SI = []
    for (x, y) in points:
        if 0 <= x < Mi:
            SI.append((x, y))
            ki += 1
    # Sort for determinism
    SI.sort()
    print(f"\nCurve E{curves[i]['id']}: M={Mi}, k_i=|S_I|={ki}")
    print(f"  First 5 points: {SI[:5]}")
    print(f"  Last 5 points: {SI[-5:]}")
    subsets.append(SI)


# ============================================================
# Step 3: Compute exact E(S_I) and E*(S_I)
# ============================================================

print("\n" + "=" * 60)
print("STEP 3: Computing exact additive energy E(S_I) and E*(S_I)")
print("=" * 60)

def compute_additive_energy(S, curve_info):
    """Compute E(S) = sum_R r_{S+S}(R)^2 and E*(S) = sum_{R != O} r_{S+S}(R)^2.

    r_{S+S}(R) = |{(P, Q) in S x S : P + Q = R}|
    """
    p = curve_info["p"]
    a = curve_info["a"]

    # Count multiplicities
    count = defaultdict(int)  # R -> r_{S+S}(R)

    n = len(S)
    for i in range(n):
        Pi = S[i]
        for j in range(n):  # include i=j and i!=j
            Pj = S[j]
            R = add_points(Pi, Pj, p, a)
            if R is not None:
                count[R] += 1

    # E(S) = sum_R r_{S+S}(R)^2 (including O)
    E_total = sum(c * c for c in count.values())

    # r_{S+S}(O)^2: count ordered pairs (P, Q) in S x S such that P + Q = O
    # P + Q = O => Q = -P, i.e., Q has same x and negated y
    # Count ordered pairs
    S_set = set(S)
    r_O = 0
    for P in S:
        neg_P = (P[0], (-P[1]) % p)
        if neg_P in S_set:
            r_O += 1

    E_star = E_total - r_O * r_O  # E*(S) = E(S) - r_{S+S}(O)^2

    return E_total, E_star, r_O, count


energy_data = []
for i, (curve, SI) in enumerate(zip(curves, subsets)):
    print(f"\nCurve E{curve['id']}: k_i = |S_I| = {len(SI)}")
    E_total, E_star, r_O, count = compute_additive_energy(SI, curve)
    print(f"  E(S_I) = E_total (including O) = {E_total}")
    print(f"  r_{{S_I+S_I}}(O) = {r_O}, so r_O^2 = {r_O*r_O}")
    print(f"  E*(S_I) = {E_star}")
    print(f"  Number of R values with non-zero multiplicity: {len(count)}")
    # Show top multiplicities
    sorted_counts = sorted(count.items(), key=lambda x: -x[1])
    print(f"  Top 5 multiplicities (R != O):")
    for R, c in sorted_counts[:5]:
        if R is not None:
            print(f"    R={R}: c={c}")
    energy_data.append((curve, SI, E_total, E_star, r_O, count))


# ============================================================
# Step 4: Generate 20 random negation-symmetric subsets
# ============================================================

print("\n" + "=" * 60)
print("STEP 4: Generating 20 deterministic random negation-symmetric subsets")
print("=" * 60)

random.seed(20261226)  # deterministic seed

# Precompute valid x-coordinates for each curve (x values that have points)
for i, curve in enumerate(curves):
    p = curve["p"]
    valid_x = []
    for x in range(p):
        rhs = (pow(x, 3, p) + curve["a"] * x + curve["b"]) % p
        if rhs == 0:
            valid_x.append(x)
        elif pow(rhs, (p - 1) // 2, p) == 1:
            valid_x.append(x)
    curve["valid_x_list"] = sorted(valid_x)
    # k_i = |S_I|
    k = len(subsets[i])
    curve["k_i"] = k
    print(f"\nCurve E{curve['id']}: k_i = {k}, number of valid x = {len(valid_x)}")


# Generate 20 random negation-symmetric subsets per curve
z_scores = []
energy_ratios = []
max_mult_vs_mean_max = []

for i, curve in enumerate(curves):
    k = curve["k_i"]
    p = curve["p"]
    valid_x_list = curve["valid_x_list"]
    half_k = k // 2  # sample this many distinct x values

    print(f"\nCurve E{curve['id']}: k={k}, half_k={half_k}, valid_x={len(valid_x_list)}")

    # Compute E*(S_I) for this curve
    __ = energy_data[i][1]; E_star_SI = energy_data[i][2]; r_O_SI = energy_data[i][3]

    # Generate 20 random negation-symmetric subsets
    E_star_sym = []
    max_multiplicities = []  # max_R!=O r_{S_sym+S_sym}(R) for each trial

    for t in range(20):
        # Sample half_k distinct x-coordinates from valid_x_list
        # random.sample is deterministic given the seed
        sampled_x = random.sample(valid_x_list, half_k)

        # Build the subset S_sym: for each sampled x, include both ±P
        S_sym = []
        for x in sampled_x:
            rhs = (pow(x, 3, p) + curve["a"] * x + curve["b"]) % p
            if rhs == 0:
                # Only one point (x, 0)
                S_sym.append((x, 0))
            else:
                y = mod_sqrt(rhs, p)
                if y is not None:
                    S_sym.append((x, y))
                    S_sym.append((x, p - y))

        # Should have exactly k points (half_k * 2, since no y=0 points for non-degenerate)
        assert len(S_sym) == k, f"Expected {k} points, got {len(S_sym)} for curve {curve['id']}, trial {t}"

        # Compute E*(S_sym)
        E_total_sym, E_star_sym_val, r_O_sym, count_sym = compute_additive_energy(S_sym, curve)
        E_star_sym.append(E_star_sym_val)

        # Compute max multiplicity for R != O
        max_mult = 0
        for R, c in count_sym.items():
            if R is not None and c > max_mult:
                max_mult = c
        max_multiplicities.append(max_mult)

    # Compute mu_i (sample mean) and sigma_i (sample std dev, n-1 denominator)
    mu = sum(E_star_sym) / 20
    variance = sum((x - mu) ** 2 for x in E_star_sym) / 19
    sigma = math.sqrt(variance)

    z = (E_star_SI - mu) / sigma if sigma != 0 else 0
    ratio = E_star_SI / mu if mu != 0 else 0

    mean_max_mult = sum(max_multiplicities) / 20

    print(f"\nCurve E{curve['id']}:")
    print(f"  E*(S_I) = {E_star_SI}")
    print(f"  mu_i = {mu:.4f}")
    print(f"  sigma_i = {sigma:.4f}")
    print(f"  z_i = (E*(S_I) - mu)/sigma = {z:.4f}")
    print(f"  E*(S_I)/mu_i = {ratio:.4f}")
    print(f"  Mean max multiplicity (R!=O) across 20 random subsets = {mean_max_mult:.4f}")

    # Max multiplicity for S_I
    _ = energy_data[i][5]; count_SI = _
    max_SI = 0
    for R, c in count_SI.items():
        if R is not None and c > max_SI:
            max_SI = c
    print(f"  max r_{{S_I+S_I}}(R) for R!=O = {max_SI}")

    z_scores.append(z)
    energy_ratios.append(ratio)
    max_mult_vs_mean_max.append((max_SI, mean_max_mult))


# ============================================================
# Step 5: Verdict
# ============================================================

print("\n" + "=" * 60)
print("STEP 5: Verdict")
print("=" * 60)

confirmed_count = sum(1 for z in z_scores if z >= 3.0)
refuted_count = sum(1 for z in z_scores if z < 3.0)

print(f"\nz-scores per curve: {z_scores}")
print(f"E*(S_I)/mu_i per curve: {energy_ratios}")
print(f"\nCurves with z_i >= 3.0: {confirmed_count} of 4")
print(f"Curves with z_i < 3.0: {refuted_count} of 4")

# Hypothesis: CONFIRMED if z_i >= 3.0 on at least 3 of 4 curves
if confirmed_count >= 3:
    verdict = "CONFIRMED"
else:
    verdict = "REFUTED"

print(f"\nVerdict: {verdict}")
print(f"(Hypothesis requires z_i >= 3.0 on at least 3 of 4 curves)")

# Report per-curve
for i in range(4):
    print(f"\nCurve E{curves[i]['id']}:")
    print(f"  z_i = {z_scores[i]:.4f} (threshold 3.0)")
    print(f"  E*(S_I)/mu_i = {energy_ratios[i]:.4f}")
    if z_scores[i] >= 3.0:
        print(f"  -> contributes to CONFIRMATION")
    else:
        print(f"  -> does not meet threshold")

# Save results for reproducibility
results = {
    "curves": [{"id": c["id"], "p": c["p"], "b": c["b"], "r": c["r"]} for c in curves],
    "z_scores": z_scores,
    "energy_ratios": energy_ratios,
    "confirmed_count": confirmed_count,
    "verdict": verdict,
    "max_multiplicity_data": {
        "S_I_max": [max_SI for _, max_SI in max_mult_vs_mean_max],
        "mean_random_max": [ms for _, ms in max_mult_vs_mean_max]
    }
}

with open("/workspace/T-9671/results.json", "w") as f:
    json.dump(results, f, indent=2)

print(f"\nResults saved to /workspace/T-9671/results.json")
print("Done!")