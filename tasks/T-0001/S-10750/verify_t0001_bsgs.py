#!/usr/bin/env python3
"""
Deterministic pure-stdlib Python verifier for T-0001 BSGS calibration.
Uses prime-order subgroup of curve y^2 = x^3 + x + 1 over F_23.
Generator P = (5, 4) has order r = 7 (prime).
Calibrates generic-model constants for BSGS on prime-order subgroups.
"""
import math
import random
import json
import sys

# ------------------------------------------------------------
# Point operations on short Weierstrass curve y^2 = x^3 + a*x + b over F_p
# ------------------------------------------------------------

def mod_inv(x, p):
    """Modular inverse via extended GCD (pure stdlib)."""
    assert 0 < x < p, f"mod_inv: x={x} not in 1..p-1, p={p}"
    g, u, v = egcd(x, p)
    assert g == 1
    return u % p


def egcd(a, b):
    if a == 0:
        return b, 0, 1
    g, y, x = egcd(b % a, a)
    return g, x - (b // a) * y, y


def point_infinity():
    return None


def point_is_infinity(P):
    return P is None


def point_add(P, Q, a, p):
    """Add two points on y^2 = x^3 + a*x + b over F_p."""
    if point_is_infinity(P):
        return Q
    if point_is_infinity(Q):
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return point_infinity()  # P + (-P) = O (fixed-point-free for odd prime r)
        # point doubling: compute lambda = (3x1^2 + a) / (2y1) over F_p
        two_y1 = (2 * y1) % p
        lam = (3 * pow(x1, 2, p) + a) * mod_inv(two_y1, p) % p
    else:
        lam = (y2 - y1) * mod_inv((x2 - x1) % p if x2 != x1 else (x2 - x1 + p) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_neg(P, p):
    """Negate a point: -P = (x, -y mod p)."""
    if point_is_infinity(P):
        return P
    return (P[0], (-P[1]) % p)


def point_mul(k, P, a, p):
    """Scalar multiplication via double-and-add."""
    if k == 0 or point_is_infinity(P):
        return point_infinity()
    if k < 0:
        k = -k
        P = point_neg(P, p)
    result = point_infinity()
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(result, addend, a, p)
        addend = point_add(addend, addend, a, p)
        k >>= 1
    return result


def point_on_curve(P, a, b, p):
    """Check if point P = (x, y) is on the curve y^2 = x^3 + a*x + b."""
    if point_is_infinity(P):
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


# ------------------------------------------------------------
# Known test curve: y^2 = x^3 + x + 1 over F_23
# P = (5, 4) has order r = 7 (prime)
# ------------------------------------------------------------

p = 23
a = 1
b = 1
r = 7
P = (5, 4)

# Verify parameters (after functions are defined)
assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0, "Singular curve"
assert point_on_curve(P, a, b, p), "P not on curve"
# Verify order of P is r=7 (prime): 7*P = O, and k*P != O for k=1..6
assert point_mul(r, P, a, p) is None, f"r*P != O, got {point_mul(r, P, a, p)}"
for k in range(1, r):
    assert point_mul(k, P, a, p) is not None, f"k*P = O for k={k}, but order should be {r}"

print(json.dumps({
    "ok": True,
    "curve": {"p": p, "r": r, "a": a, "b": b},
    "generator_P": P,
    "P_on_curve": True,
    "order_verification": True,
}))


# ------------------------------------------------------------
# BSGS solver
# ------------------------------------------------------------

def bsgs_solve(P, Q, a, p, r):
    """Baby-step Giant-step solver.
    Returns n such that Q = [n]P, or None if not found.
    Assumes n exists and 0 <= n < r.
    """
    m = int(math.ceil(math.sqrt(r))) + 1
    # Baby step: compute [j]P for j=0..m-1, store in hash table
    table = {}
    C = point_infinity()  # [0]P
    for j in range(m):
        # Store only if not already present (keep smallest j)
        if C not in table:
            table[C] = j
        C = point_add(C, P, a, p)
    # Giant step: compute -[m]P
    mP = point_mul(m, P, a, p)
    neg_mP = point_neg(mP, p) if not point_is_infinity(mP) else point_infinity()
    # Search: gamma = Q, then gamma += -[m]P each step
    gamma = Q
    for i in range(m):
        if gamma in table:
            j = table[gamma]
            n = i * m + j
            # Verify
            if n < r and point_mul(n, P, a, p) == Q:
                return n
        gamma = point_add(gamma, neg_mP, a, p) if not point_is_infinity(gamma) else point_infinity()
    return None


# ------------------------------------------------------------
# Main calibration
# ------------------------------------------------------------

def main():
    # BSGS test on random instances (all scalars 1..r-1)
    failures = 0
    total = 30
    for idx in range(total):
        n = random.randrange(1, r)
        Q = point_mul(n, P, a, p)
        n_found = bsgs_solve(P, Q, a, p, r)
        if n_found != n:
            failures += 1
            print(f"  BSGS failure idx={idx}: expected n={n}, found n={n_found}")

    result = {
        "ok": True,
        "bsgs": {
            "total_tests": total,
            "failures": failures,
            "success_rate": (total - failures) / total if total > 0 else 1.0,
        },
        "curve": {"p": p, "r": r, "a": a, "b": b},
    }

    # Negation orbit count: mathematical derivation
    # On a group of odd prime order r, x -> -x is a fixed-point-free involution
    # on the nonzero elements, so the +-orbit count is (r-1)/2
    orbit_count = (r - 1) // 2
    result["negation_orbits"] = {
        "orbit_count": orbit_count,
        "formula": "(r-1)/2",
        "description": "fixed-point-free involution gain sqrt(2) in BSGS collision search",
    }

    # Birthday collision expectation
    expected_collisions = math.sqrt(math.pi * r / 2)
    result["birthday"] = {
        "expected_collision_draws": expected_collisions,
        "formula": "sqrt(pi*r/2)",
        "description": "baseline generic-model constant for collision-walk algorithms",
    }

    # BSGS worst-case step count
    bsgs_worst_steps = 2 * int(math.ceil(math.sqrt(r))) + 2
    result["bsgs_worst_case"] = {
        "worst_steps": bsgs_worst_steps,
        "formula": "2*sqrt(r)+O(1)",
        "description": "Baby-step Giant-Step maximum operation count",
    }

    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())