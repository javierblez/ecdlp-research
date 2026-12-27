#!/usr/bin/env python3
"""
T-9756: Lag-1 and lag-2 x-coordinate autocorrelation along full scalar orbits
on prime-order E(F_p).

Curves: y^2 = x^3 + x + b over F_p, all prime order r.
Test whether x(kP) mod p exhibits statistically significant lag-1 or lag-2
linear autocorrelation.
"""

import math
import json
from collections import Counter

# === Curve parameters ===
curves = [
    {"id": 1, "p": 4001, "a": 1, "b": 27, "r": 4019},
    {"id": 2, "p": 8009, "a": 1, "b": 77, "r": 7919},
    {"id": 3, "p": 12007, "a": 1, "b": 28, "r": 12043},
    {"id": 4, "p": 16001, "a": 1, "b": 26, "r": 15859},
]


def modinv(a, m):
    """Extended Euclidean algorithm for modular inverse."""
    return pow(a, -1, m)


def point_add(Ox, Oy, Px, Py, p, a):
    """Add two points on y^2 = x^3 + ax + b over F_p."""
    if Ox is None:
        return (Px, Py)
    if Oy is None:
        return (Ox, Oy)
    if Px == Ox:
        if Py != Oy:
            return (None, None)  # point at infinity
        # Point doubling
        lam = (3 * Px * Px + a) * modinv(2 * Py, p) % p
    else:
        lam = (Py - Oy) * modinv(Px - Ox, p) % p
    Ox3 = (lam * lam - Ox - Px) % p
    Oy3 = (lam * (Ox - Ox3) - Oy) % p
    return (Ox3, Oy3)


def point_mul(k, Px, Py, p, a):
    """Scalar multiplication using double-and-add."""
    if k == 0:
        return (None, None)
    if k < 0:
        # Negate the point
        k = -k
        Py = (-Py) % p
    result = (None, None)  # point at infinity
    addend = (Px, Py)
    while k > 0:
        if k & 1:
            result = point_add(result[0], result[1], addend[0], addend[1], p, a)
        addend = point_add(addend[0], addend[1], addend[0], addend[1], p, a)
        k >>= 1
    return result


def verify_order(Px, Py, p, a, r):
    """Verify that the point has order r: r*P = O (point at infinity)."""
    res_x, res_y = point_mul(r, Px, Py, p, a)
    return res_x is None and res_y is None


def find_generator(p, a, b, r):
    """Find the generator point with minimal x >= 0, then minimal y in [0, (p-1)/2]."""
    for x in range(p):
        # Compute y^2 = x^3 + ax + b mod p
        y_sq = (x * x * x + a * x + b) % p
        # Try to find y
        # We'll check both y and -y
        # Use Tonelli-Shanks or just brute force for small p
        if y_sq == 0:
            y = 0
            return (x, y)
        # Try to find modular square root
        # For small primes, brute force
        for y in range(p):
            if (y * y) % p == y_sq:
                # Check minimal y in [0, (p-1)/2]
                if y <= (p - 1) // 2:
                    # Check order
                    if verify_order(x, y, p, a, r):
                        return (x, y)
                else:
                    # The negative one might be in range
                    y_neg = p - y
                    if y_neg <= (p - 1) // 2 and y_neg != y:
                        if verify_order(x, y_neg, p, a, r):
                            return (x, y_neg)
        # Also check y=0 case already handled
    return None


def find_all_generators(p, a, b, r):
    """Find all points of order r (the generator candidates)."""
    generators = []
    for x in range(p):
        y_sq = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == y_sq:
                if verify_order(x, y, p, a, r):
                    # Normalize: minimal y in [0, (p-1)/2]
                    y_norm = y if y <= (p - 1) // 2 else p - y
                    if y_norm != 0 or y != 0:
                        # Only add if not already added
                        if (x, y_norm) not in generators and (x, p - y_norm) not in generators:
                            generators.append((x, y_norm))
    return generators


def compute_x_coordinates(Px, Py, p, a, r):
    """Compute x(kP) for k = 1, ..., r-1."""
    x_coords = []
    for k in range(1, r):
        kx, ky = point_mul(k, Px, Py, p, a)
        x_coords.append(kx)
    return x_coords


def pearson_corr(x, y):
    """Compute Pearson correlation coefficient of two lists."""
    n = len(x)
    if n == 0:
        return 0.0
    mean_x = sum(x) / n
    mean_y = sum(y) / n
    num = sum((xi - mean_x) * (yi - mean_y) for xi, yi in zip(x, y))
    den_x = math.sqrt(sum((xi - mean_x) ** 2 for xi in x))
    den_y = math.sqrt(sum((yi - mean_y) ** 2 for yi in y))
    if den_x == 0 or den_y == 0:
        return 0.0
    return num / (den_x * den_y)


def main():
    results = []

    for curve in curves:
        idx = curve["id"]
        p = curve["p"]
        a = curve["a"]
        b = curve["b"]
        r = curve["r"]

        print(f"\n=== Curve E_{idx}: p={p}, a={a}, b={b}, r={r} ===")

        # Step 1: Find the deterministic generator
        # Pick the point with minimal x_0 >= 0 and minimal y_0 in [0, (p-1)/2]
        gen = find_generator(p, a, b, r)
        if gen is None:
            print(f"ERROR: No generator found for E_{idx}")
            continue

        Px, Py = gen
        print(f"Generator P_{idx} = ({Px}, {Py})")

        # Verify the order
        assert verify_order(Px, Py, p, a, r), f"Generator order not {r} for E_{idx}"

        # Step 2: Enumerate x(kP) for k = 1, ..., r-1
        x_coords = compute_x_coordinates(Px, Py, p, a, r)
        print(f"Computed {len(x_coords)} x-coordinates (k=1..{r-1})")

        # Step 3: Compute lag-1 and lag-2 Pearson correlations
        # lag-1: Corr((x_k)_{k=1}^{r-2}, (x_{k+1})_{k=1}^{r-2})
        rho1 = pearson_corr(x_coords[:-1], x_coords[1:])
        # lag-2: Corr((x_k)_{k=1}^{r-3}, (x_{k+2})_{k=1}^{r-3})
        rho2 = pearson_corr(x_coords[:-2], x_coords[2:])

        n1 = len(x_coords) - 1  # = r - 2
        n2 = len(x_coords) - 2  # = r - 3

        z1 = rho1 * math.sqrt(n1 - 2) if n1 >= 4 else 0
        z2 = rho2 * math.sqrt(n2 - 2) if n2 >= 4 else 0

        print(f"Lag-1: rho_1 = {rho1:.6f}, n = {n1}, z_1 = {rho1 * math.sqrt(n1 - 2):.6f}" if n1 >= 4 else f"Lag-1: rho_1 = {rho1:.6f}, n = {n1}")
        print(f"Lag-2: rho_2 = {rho2:.6f}, n = {n2}, z_2 = {rho2 * math.sqrt(n2 - 2):.6f}" if n2 >= 4 else f"Lag-2: rho_2 = {rho2:.6f}, n = {n2}")

        # Check hypothesis
        max_z = max(abs(z1), abs(z2)) if n1 >= 4 and n2 >= 4 else (abs(z1) if n1 >= 4 else abs(z2))

        hypothesis_pass = max_z >= 3.0
        print(f"max(|z_1|, |z_2|) = {max_z:.6f} >= 3.0? {hypothesis_pass}")

        results.append({
            "curve": idx,
            "p": p,
            "r": r,
            "Px": Px,
            "Py": Py,
            "rho1": rho1,
            "rho2": rho2,
            "z1": z1,
            "z2": z2,
            "max_z": max_z,
            "hypothesis_pass": hypothesis_pass,
            "n1": n1,
            "n2": n2,
        })

    # Summary
    print("\n\n=== SUMMARY ===")
    confirmed = 0
    refuted = 0
    for r in results:
        print(f"E_{r['curve']}: max(|z_1|, |z_2|) = {r['max_z']:.6f}, hypothesis_pass = {r['hypothesis_pass']}")
        if r["hypothesis_pass"]:
            confirmed += 1
        else:
            refuted += 1

    total_confirmed = sum(1 for r in results if r["hypothesis_pass"])
    print(f"\n{total_confirmed} of {len(results)} curves support the hypothesis.")

    if total_confirmed >= 3:
        print("VERDICT: CONFIRMED - hypothesis supported on at least 3 of 4 curves")
    else:
        print("VERDICT: REFUTED - hypothesis refuted - fewer than 3 curves support it")

    # Output JSON for reproduction check
    summary = {
        "ok": True,
        "curves_tested": len(results),
        "curves_supporting": total_confirmed,
        "max_z_per_curve": {f"E_{r['curve']}": r['max_z'] for r in results},
        "verdict": "CONFIRMED" if total_confirmed >= 3 else "REFUTED",
        "hypothesis": "max(|z_1|, |z_2|) >= 3.0 on at least 3 of 4 curves"
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()