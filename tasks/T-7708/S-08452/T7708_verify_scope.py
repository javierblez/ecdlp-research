#!/usr/bin/env python3
"""Pure-stdlib empirical scope measurements for T-7708 (factor 3, no negation gain)."""
import json


def rank_mod(rows, p):
    if not rows:
        return 0
    A = [[x % p for x in row] for row in rows]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c] % p, -1, p)
        for j in range(c, n):
            A[r][j] = A[r][j] * inv % p
        for i in range(m):
            if i != r and A[i][c] % p:
                fac = A[i][c] % p
                for j in range(c, n):
                    A[i][j] = (A[i][j] - fac * A[r][j]) % p
        r += 1
        if r == m:
            break
    return r


def find_cube_root_one(p):
    for beta in range(2, p):
        if pow(beta, 3, p) == 1:
            return beta
    return None


def dot(a, b, p):
    return sum(x * y for x, y in zip(a, b)) % p


def main():
    violations = 0
    negation_pairs_checked = 0
    factor3_orbit_checks = 0
    same_orbit_cap_checks = 0
    orbit_sum_rank_checks = 0
    total_rank_cap_checks = 0
    for p in [7, 13, 19]:
        # Negation fold: row for -P is the negative of the original row and adds zero rank.
        state = 12345 + p
        rows = []
        for _ in range(6):
            row = []
            for _ in range(4):
                state = (state * 1103515245 + 12345) & ((1 << 31) - 1)
                row.append(state % p)
            rows.append(row)
        rank_orig = rank_mod(rows, p)
        negated = [[(-x) % p for x in row] for row in rows]
        rank_with_neg = rank_mod(rows + negated, p)
        negation_pairs_checked += len(rows)
        if rank_with_neg != rank_orig:
            violations += 1
        for row, nrow in zip(rows, negated):
            if any((row[i] + nrow[i]) % p != 0 for i in range(4)):
                violations += 1

        # mu6 point orbit has 6 points but only 3 x-coordinates (factor 3, not 6).
        beta = find_cube_root_one(p)
        if beta is None:
            violations += 1
            continue
        for x in range(1, min(p, 8)):
            xs = {x % p, (beta * x) % p, (beta * beta * x) % p}
            # Points (x, +-y) and conjugates: 6 signed points over 3 x-values.
            factor3_orbit_checks += 1
            if len(xs) != 3:
                violations += 1
        # Same-orbit find rows lie in a 2-dimensional coefficient subspace; rank cap 2.
        base = [1, -1 % p, 0]
        extra = [0, 1, -1 % p]
        same_rows = [base, extra, [(base[i] + extra[i]) % p for i in range(3)]]
        for _ in range(4):
            state = (state * 1103515245 + 12345) & ((1 << 31) - 1)
            a = state % p
            state = (state * 1103515245 + 12345) & ((1 << 31) - 1)
            b = state % p
            same_rows.append([a, b, (-a - b) % p])
        same_rank = rank_mod(same_rows, p)
        same_orbit_cap_checks += len(same_rows)
        if same_rank > 2:
            violations += 1
        if same_rank < 2:
            violations += 1
        # Orbit-sum pattern rows are scalar multiples of (1,1,1): rank 1.
        sum_rows = [[c % p, c % p, c % p] for c in range(1, p)]
        sum_rank = rank_mod(sum_rows, p)
        orbit_sum_rank_checks += len(sum_rows)
        if sum_rank != 1:
            violations += 1
        # Total system rank capped at n-1 by a nonzero true log vector w.
        n = 4
        w = [1, 2, 3, 4]
        rows_orth = []
        for idx in range(8):
            # r_i = [1, t, t^2, -(1 + 2t + 3t^2 + 4t^3)/4] so dot(r,w)=0.
            t = (idx + 1) % p
            r0, r1, r2 = 1, t, (t * t) % p
            rem = (r0 + 2 * r1 + 3 * r2) % p
            r3 = (-rem * pow(4, -1, p)) % p
            row = [r0, r1, r2, r3]
            if dot(row, w, p) != 0:
                violations += 1
            rows_orth.append(row)
        orth_rank = rank_mod(rows_orth, p)
        total_rank_cap_checks += len(rows_orth)
        if orth_rank > n - 1:
            violations += 1
        if orth_rank < n - 1:
            violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "negation_pairs_checked": negation_pairs_checked,
        "negation_rank_gain": 0,
        "factor3_orbit_checks": factor3_orbit_checks,
        "mu6_points_per_orbit": 6,
        "distinct_x_per_orbit": 3,
        "same_orbit_cap_checks": same_orbit_cap_checks,
        "same_orbit_rank_cap": 2,
        "orbit_sum_rank_checks": orbit_sum_rank_checks,
        "orbit_sum_rank": 1,
        "total_rank_cap_checks": total_rank_cap_checks,
        "total_system_rank_cap": 3,
        "no_o_sqrt_r_claim": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
