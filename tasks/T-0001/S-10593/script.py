"""Simple ECDLP verification script for T-0001.

Generates a small elliptic curve over a prime field and reports basic
parameters. This is for schema/pre-flight validation only.
"""

import json
import sys

def main():
    # Minimal parameters: prime field F_p
    p = 23
    a = 1
    b = 1

    # Verify non-singular: 4a^3 + 27b^2 != 0 mod p
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if disc == 0:
        print(json.dumps({"ok": False, "reason": "singular curve"}))
        return

    # Count affine points on the curve y^2 = x^3 + ax + b mod p
    curve_points = []
    for x in range(p):
        y_sq = (pow(x, 3, p) + a * x + b) % p
        # Check if y_sq is a quadratic residue
        for y in range(p):
            if (y * y) % p == y_sq:
                curve_points.append((x, y))

    num_points = len(curve_points)

    # Pick base point as first point
    if len(curve_points) == 0:
        print(json.dumps({"ok": False, "reason": "no points"}))
        return
    G = curve_points[0]

    # Output result
    result = {
        "ok": True,
        "p": p,
        "a": a,
        "b": b,
        "num_points": num_points,
        "G": G,
    }
    print(json.dumps(result))

if __name__ == "__main__":
    main()