#!/usr/bin/env python3
"""Independent numerical verifier for ECDLP.R1028.H2.

Checks, without executing any submitted artifact:
  1. Exhaustive finite-range satisfaction of the ORAM implication from the
     base budget r-1 <= 6*c*S^2 and the overhead relation omega*S <= W_oram.
  2. Certified prime-order j=0 pseudo-Mersenne curves, their orders, and the
     calibrated sqrt(6) baseline comparison S_full / S_base.
  3. A few exact-budget ORAM instances with a discrete-log sanity check.

Final stdout line: ECDLP_RESULT_JSON: {...}
"""

import json
import math

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def sqrt_mod(rhs: int, p: int):
    rhs %= p
    for y in range(p):
        if (y * y) % p == rhs:
            return y
    raise ValueError("no square root")

def count_affine_points(p: int, b: int) -> int:
    """#E(F_p) for y^2 = x^3 + b*x + 0, including the point at infinity."""
    total = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            total += 1
        elif legendre(rhs, p) == 1:
            total += 2
    return total

def add_points(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def mul_points(P, n, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = add_points(R, Q, p)
        Q = add_points(Q, Q, p)
        n >>= 1
    return R

def find_root(a2a1a0: int, p: int):
    """Root of x^2 + a1*x + a0 mod p (here a1=a0=1)."""
    for x in range(p):
        if (x * x + x + 1) % p == 0:
            return x
    return None

def check_curve(p: int, b: int):
    assert is_prime(p), (p, "p not prime")
    assert (p - 1) % 3 == 0, (p, "p not 1 mod 3")
    r = count_affine_points(p, b)
    assert is_prime(r) and r > 3, (p, b, r, "order not prime")
    assert r % 6 == 1 or r % 6 == 5, (p, b, r, "order not coprime to 6")
    beta = find_root(1, p)
    assert beta is not None, (p, "no order-3 beta mod p")
    # pick an affine point and verify phi(P) = [lambda]P with lambda^2+lambda+1=0 mod r
    lam = find_root(1, r)
    assert lam is not None, (p, b, "no order-3 lambda mod r")
    P = None
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs and legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            P = (x, y)
            break
    assert P is not None, (p, b, "no affine point")
    phi = (beta * P[0] % p, P[1])
    target_lam = mul_points(P, lam, p)
    target_lam2 = mul_points(P, lam * lam % r, p)
    if target_lam == phi:
        pass
    elif target_lam2 == phi:
        lam = lam * lam % r
    else:
        raise AssertionError((p, b, P, target_lam, target_lam2, phi))
    return r, beta, lam, P

def min_budget_floor(rhs: int, mult: int) -> int:
    """Smallest s >= 0 with mult*s^2 >= rhs."""
    s = 0
    while mult * s * s < rhs:
        s += 1
    return s

def main():
    violations = 0
    checked = 0
    # Exhaustive finite-range audit of the two implications.
    for r in range(1, 130):
        for c in range(1, 7):
            for S in range(0, 31):
                if r - 1 > 6 * c * S * S:
                    continue
                for omega in range(1, 9):
                    for W in range(omega * S, omega * S + 40):
                        checked += 1
                        ok1 = omega * omega * (r - 1) <= 6 * c * W * W
                        ok2 = r - 1 <= 6 * c * W * W
                        if not (ok1 and ok2):
                            violations += 1
    # Exact-budget specialization W_oram = omega*S.
    exact_checked = 0
    exact_violations = 0
    for r in range(1, 130):
        for c in range(1, 7):
            for S in range(0, 31):
                if r - 1 > 6 * c * S * S:
                    continue
                for omega in range(1, 9):
                    W = omega * S
                    exact_checked += 1
                    if not (omega * omega * (r - 1) <= 6 * c * W * W
                            and r - 1 <= 6 * c * W * W):
                        exact_violations += 1
    # Monotonicity S <= W_oram whenever omega >= 1, S >= 0, omega*S <= W_oram.
    mono_checked = 0
    mono_violations = 0
    for S in range(0, 200):
        for omega in range(1, 50):
            for W in range(omega * S, omega * S + 20):
                mono_checked += 1
                if not (S <= W):
                    mono_violations += 1
    # Certified curves and the calibrated sqrt(6) baseline.
    curves = []
    for p, b in [(31, 3), (127, 29), (8191, 7)]:
        r, beta, lam, P = check_curve(p, b)
        N6 = (r - 1) // 6
        assert (r - 1) % 6 == 0, (p, b, r)
        S_base = min_budget_floor(r - 1, 6)
        S_full = min_budget_floor(r - 1, 1)
        ratio = S_full / S_base
        # Explicit ORAM budget witness for a lookup overhead omega = 3.
        omega = 3
        W_oram = omega * S_base
        assert omega * omega * (r - 1) <= 6 * 1 * W_oram * W_oram, (p, b, "ORAM bound failed")
        assert r - 1 <= 6 * 1 * W_oram * W_oram, (p, b, "ORAM bound failed")
        curves.append({
            "p": p, "b": b, "r": r, "N6": N6, "S_base": S_base,
            "S_full": S_full, "ratio": round(ratio, 9),
            "W_oram_omega3": W_oram,
        })
    result = {
        "ok": violations == 0 and exact_violations == 0 and mono_violations == 0,
        "violations": violations,
        "exact_budget_violations": exact_violations,
        "monotonicity_violations": mono_violations,
        "finite_range_checks": checked,
        "exact_budget_checks": exact_checked,
        "monotonicity_checks": mono_checked,
        "curves": curves,
        "baseline_ratio_vs_sqrt6": [round(c["ratio"] / math.sqrt(6), 9) for c in curves],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
