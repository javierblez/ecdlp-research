#!/usr/bin/env python3
"""Deterministic stdlib verifier for ECDLP.R1022.H2 (G6 batch conservation).

Checks:
1. Integer conservation over parameter grids: from
   M >= 1, M*(r-1) <= 6*c*W_batch^2 and W_batch <= M*W_per,
   both r-1 <= 6*c*W_batch^2 and r-1 <= 6*c*M*W_per^2 hold.
2. Orbit-space equivalence: with r-1 = 6*N6, the batch budget is equivalent
   to c*W_batch^2 >= M*N6.
3. Concrete free G6 action on the prime-order j=0 curve E: y^2 = x^3 + 3
   over F_7 (r = 13, N6 = 2 orbits of size 6).
4. sqrt(6) baseline and amortized sqrt(M) scaling table (no o(sqrt r)).
"""
import json
import math


def is_prime(n):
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


def ceil_sqrt_frac(num, den):
    """Smallest integer w >= 0 with den*w^2 >= num (num, den > 0)."""
    if num <= 0:
        return 0
    w = math.isqrt(num // den)
    while den * w * w < num:
        w += 1
    return w


def check_integer_grid():
    cases = 0
    violations = 0
    orbit_checks = 0
    # r-1 divisible by 6 so N6=(r-1)/6 is an integer orbit count.
    for r in range(7, 205, 6):
        N6 = (r - 1) // 6
        for M in range(1, 17):
            for c in range(1, 7):
                wmin = ceil_sqrt_frac(M * N6, c)  # c*w^2 >= M*N6
                for delta in (0, 1, 2):
                    Wb = wmin + delta
                    if c * Wb * Wb < M * N6:
                        continue
                    # Orbit-space equivalence c*Wb^2 >= M*N6  <=>  6*c*Wb^2 >= M*(r-1)
                    eq = (6 * c * Wb * Wb >= M * (r - 1))
                    orbit_checks += 1
                    if not eq:
                        violations += 1
                    # Choose per-target work on/above the batch average.
                    wper_min = (Wb + M - 1) // M
                    for dper in (0, 1, 3):
                        Wp = wper_min + dper
                        if Wb > M * Wp:
                            continue
                        cases += 1
                        if not (6 * c * Wb * Wb >= r - 1):
                            violations += 1
                        if not (6 * c * M * Wp * Wp >= r - 1):
                            violations += 1
    return cases, orbit_checks, violations


def check_concrete_g6_curve():
    """E: y^2 = x^3 + 3 over F_7 has #E(F_7)=13 and free G6 action."""
    p, b = 7, 3
    pts = []
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        else:
            for y in range(p):
                if y * y % p == rhs:
                    pts.append((x, y))
    r = len(pts) + 1  # include point at infinity
    beta = 2  # beta^2 + beta + 1 = 4 + 2 + 1 = 7 = 0 mod 7
    ok = is_prime(p) and is_prime(r) and r == 13 and (r - 1) % 6 == 0
    ok = ok and len(pts) == 12 and (beta * beta + beta + 1) % p == 0
    # Build G6 = <-1, phi> action on affine points, phi(x,y)=(beta*x, y).
    affine = set(pts)
    seen = set()
    orbit_sizes = []
    for pt in affine:
        if pt in seen:
            continue
        orbit = set()
        for sy in (1, -1):
            for k in range(3):
                bx = (pow(beta, k, p) * pt[0]) % p
                y = (sy * pt[1]) % p
                orbit.add((bx, y))
        if not orbit <= affine:
            ok = False
        orbit_sizes.append(len(orbit))
        seen |= orbit
    if seen != affine:
        ok = False
    if orbit_sizes != [6, 6]:
        ok = False
    return r, (r - 1) // 6, orbit_sizes, 1 if ok else 0


def baseline_table():
    # Deterministic sample prime orders r == 1 (mod 6).
    rs = []
    cand = 1009
    while len(rs) < 4:
        if is_prime(cand) and (cand - 1) % 6 == 0:
            rs.append(cand)
        cand += 1
    # Add larger fixed certified prime orders.
    for r in (10009, 100003, 1000003):
        if is_prime(r) and (r - 1) % 6 == 0:
            rs.append(r)
    rows = []
    ok = True
    # Calibrated order-6 rho baseline: N6=(r-1)/6, expected steps ~ sqrt(pi*N6/2),
    # full rho ~ sqrt(pi*r/2); ratio -> sqrt(6).
    for r in rs:
        N6 = (r - 1) // 6
        l6 = math.sqrt(math.pi * N6 / 2.0)
        lfull = math.sqrt(math.pi * r / 2.0)
        ratio = lfull / l6
        if abs(ratio - math.sqrt(6.0)) > 0.02:
            ok = False
        for M in (1, 4, 16):
            # Lower-bound scale from 6*c*W_batch^2 >= M*(r-1), c=1,
            # and per-target floor 6*c*M*W_per^2 >= r-1.
            batch_scale = math.sqrt(M * (r - 1) / 6.0)
            per_scale = batch_scale / M
            single_scale = math.sqrt((r - 1) / 6.0)
            amort_ratio = per_scale / single_scale  # = 1/sqrt(M)
            if abs(amort_ratio - 1.0 / math.sqrt(M)) > 1e-12:
                ok = False
            rows.append((r, M, batch_scale, per_scale, amort_ratio))
    # Verify sqrt(M) amortized factor exactly and fixed-M sqrt(r) scaling.
    for M in (1, 4, 16):
        sub = [row for row in rows if row[1] == M]
        # per_scale / sqrt((r-1)) equals 1/sqrt(6*M) for every r.
        target = 1.0 / math.sqrt(6.0 * M)
        for r, _, _, per_scale, _ in sub:
            if abs(per_scale / math.sqrt(r - 1) - target) > 1e-12:
                ok = False
    return len(rs), 1 if ok else 0


def main():
    cases, orbit_checks, viol_grid = check_integer_grid()
    r, N6, orbit_sizes, ok_curve = check_concrete_g6_curve()
    n_primes, ok_base = baseline_table()
    ok = (viol_grid == 0 and ok_curve == 1 and ok_base == 1)
    result = {
        "ok": ok,
        "integer_cases": cases,
        "orbit_equivalence_checks": orbit_checks,
        "grid_violations": viol_grid,
        "example_curve_p": 7,
        "example_curve_b": 3,
        "example_curve_r": r,
        "example_N6": N6,
        "example_orbit_count": len(orbit_sizes),
        "example_free_orbits_ok": 1 if all(s == 6 for s in orbit_sizes) else 0,
        "baseline_primes": n_primes,
        "baseline_ok": ok_base,
        "baseline_value_ok": ok_base,
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
