#!/usr/bin/env python3
"""
T-9433 (ECDLP.R970J0.H1, Wave R970 on T-0104):
Pure-stdlib deterministic cross-check of Eisenstein norm multiplicativity,
non-negativity, definiteness, coordinate bounds, exact 6-unit classification,
unit-action & conjugation invariance, and secp256k1 Eisenstein prime norm.

Flat timing-free ECDLP_RESULT_JSON on final stdout line; raw timing on stderr only.
"""

import json
import random
import sys
import time

SEED = 9433
SECP256K1_P = (1 << 256) - (1 << 32) - 977
SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
# secp256k1 Frobenius trace t = p + 1 - n and Eisenstein prime pi = a + b*omega (N(pi) = p, N(pi-1) = n)
SECP256K1_T = SECP256K1_P + 1 - SECP256K1_N


def eis_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def eis_mul(a: int, b: int, c: int, d: int):
    return (a * c - b * d, a * d + b * c - b * d)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Exhaustive box check on [-20, 20]^2: non-negativity, definiteness, 6-unit classification, bounds
    box_pts = 0
    zeros_found = []
    units_found = []
    for a in range(-20, 21):
        for b in range(-20, 21):
            box_pts += 1
            n = eis_norm(a, b)
            if n < 0:
                violations += 1
            if 4 * n != (2 * a - b) ** 2 + 3 * b * b:
                violations += 1
            if 3 * a * a > 4 * n or 3 * b * b > 4 * n:
                violations += 1
            if n == 0:
                zeros_found.append((a, b))
            if n == 1:
                units_found.append((a, b))
            # Conjugation & unit-action invariance
            if eis_norm(a - b, -b) != n or eis_norm(b, b - a) != n or eis_norm(-b, a - b) != n or eis_norm(-a, -b) != n:
                violations += 1

    expected_units = sorted([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)])
    if zeros_found != [(0, 0)]:
        violations += 1
    if sorted(units_found) != expected_units:
        violations += 1

    # 2. Random multiplicativity & parallelogram checks (10,000 quadruples across wide ranges)
    mul_checks = 0
    parallelogram_checks = 0
    for _ in range(10000):
        a = rng.randrange(-10**9, 10**9)
        b = rng.randrange(-10**9, 10**9)
        c = rng.randrange(-10**9, 10**9)
        d = rng.randrange(-10**9, 10**9)
        pa, pb = eis_mul(a, b, c, d)
        if eis_norm(pa, pb) == eis_norm(a, b) * eis_norm(c, d):
            mul_checks += 1
        else:
            violations += 1
        if eis_norm(a + c, b + d) + eis_norm(a - c, b - d) == 2 * (eis_norm(a, b) + eis_norm(c, d)):
            parallelogram_checks += 1
        else:
            violations += 1

    # 3. secp256k1 Eisenstein prime check: 4p = t^2 + 3*y^2 => pi = ((t+y)/2) + y*omega has N(pi)=p, N(pi-1)=n
    disc = 4 * SECP256K1_P - SECP256K1_T * SECP256K1_T
    assert disc % 3 == 0
    y2 = disc // 3
    y = int(y2 ** 0.5)
    # Exact integer square root via Newton's method
    import math
    y = math.isqrt(y2)
    assert y * y == y2
    a_pi = (SECP256K1_T + y) // 2
    b_pi = y
    secp_norm_p_ok = (eis_norm(a_pi, b_pi) == SECP256K1_P)
    secp_norm_n_ok = (eis_norm(a_pi - 1, b_pi) == SECP256K1_N)
    if not (secp_norm_p_ok and secp_norm_n_ok):
        violations += 1

    # Check product of pi and (pi - 1) satisfies norm multiplicativity at 256-bit scale
    prod_a, prod_b = eis_mul(a_pi, b_pi, a_pi - 1, b_pi)
    secp_mul_ok = (eis_norm(prod_a, prod_b) == SECP256K1_P * SECP256K1_N)
    if not secp_mul_ok:
        violations += 1

    print("T-9433 (ECDLP.R970J0.H1) Eisenstein Norm Verification")
    print(f"Box [-20,20]^2: {box_pts} pts checked, zeros={len(zeros_found)}, units={len(units_found)}")
    print(f"Random checks: multiplicativity={mul_checks}/10000, parallelogram={parallelogram_checks}/10000")
    print(f"secp256k1: N(pi)==p ({secp_norm_p_ok}), N(pi-1)==n ({secp_norm_n_ok}), N(pi*(pi-1))==p*n ({secp_mul_ok})")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9433",
        "seed": SEED,
        "box_points_checked": box_pts,
        "zeros_in_box": len(zeros_found),
        "units_in_box": len(units_found),
        "multiplicativity_checks": mul_checks,
        "parallelogram_checks": parallelogram_checks,
        "secp256k1_norm_p_ok": secp_norm_p_ok,
        "secp256k1_norm_n_ok": secp_norm_n_ok,
        "secp256k1_mul_ok": secp_mul_ok,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
