#!/usr/bin/env python3
"""
T-10601: deterministic Xedni lifting / height-growth census and BSGS baseline.

All computations are pure Python 3 standard library, deterministic (fixed seed),
and independent of any external files.  For three certified prime-order curves
over F_p (p in {1009, 10007, 100003}) with inline parameters (p, a, b, P, r):

1. Verify that the inline curve has prime order r (using exact Legendre point
   counting), that [r]P = infinity, and that the sampled points lie in <P>.
2. For u in {4, 5, 6}, lift u points R_1, ..., R_u from E(F_p) to integer
   coordinates (centered residues).  First solve the Weierstrass
   linear-interpolation system modulo p and check that it recovers the original
   coefficients (a1, a2, a3, a4, a6) = (0, 0, 0, a, b).  Then solve the exact
   linear system over Q:
     - u = 4: gauge a1 = 0, solve the resulting 4x4 system;
     - u = 5: solve the 5x5 system for (a1, a2, a3, a4, a6);
     - u = 6: the 6x5 system is overdetermined, so allow the leading X^3
       coefficient c3 to vary in the generalized Weierstrass equation
       Y^2 + a1 X Y + a3 Y = c3 X^3 + a2 X^2 + a4 X + a6, solve 6x6 exactly,
       and transform to standard Weierstrass form via X = c3 X', Y = c3^2 Y'.
   Measure exact bit lengths of the rational Weierstrass coefficients and
   discriminant, the naive heights of the lifted points, and the naive height
   growth of the small multiples [k]R_1 on the lifted curve (k = 1..5).
3. Run a full-range classical BSGS baseline on three seeded target scalars Q =
   [n]P per curve, verifying every recovered scalar by checking [n]P = Q, and
   report operation counts divided by sqrt(r).

The final stdout line is ECDLP_RESULT_JSON: {...} with "ok": true.
"""

import json
import math
import random
from fractions import Fraction

SEED = 20261231
CURVES = [
    # (p, a, b, P=(x, y), r) with r = #E(F_p) prime and [r]P = O
    (1009, 1, 14, (0, 584), 1013),
    (10007, 1, 28, (2, 5425), 9851),
    (100003, 1, 5, (2, 86328), 99707),
]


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


def legendre_symbol(n, p):
    n %= p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


def curve_order(p, a, b):
    """Exact point count of y^2 = x^3 + a x + b over F_p."""
    total = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 0:
            total += 1
        elif ls == 1:
            total += 2
    return total


def ec_add_mod(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_mod(k, P, a, p):
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add_mod(R, B, a, p)
        B = ec_add_mod(B, B, a, p)
        k >>= 1
    return R


def centered(v, p):
    v %= p
    return v if v <= p // 2 else v - p


def frac_bits(f):
    """Bit length of a rational number's numerator/denominator (height proxy)."""
    return max(abs(f.numerator).bit_length(), f.denominator.bit_length())


def solve_linear_mod_p(A, b, p):
    """Return (rank, unique_solution_or_None) for A x = b over F_p."""
    n = len(A)
    m = len(A[0])
    M = [[A[i][j] % p for j in range(m)] + [b[i] % p] for i in range(n)]
    r = 0
    pivots = []
    for c in range(m):
        pr = None
        for i in range(r, n):
            if M[i][c] % p != 0:
                pr = i
                break
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] % p != 0:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % p for j in range(m + 1)]
        pivots.append(c)
        r += 1
        if r == n:
            break
    for i in range(r, n):
        if all(M[i][j] % p == 0 for j in range(m)) and M[i][m] % p != 0:
            return r, None
    if n == m and r == m:
        sol = [0] * m
        for i, c in enumerate(pivots):
            sol[c] = M[i][m] % p
        return r, sol
    return r, None


def solve_linear_q(A, b):
    """Exact rational Gaussian elimination for a square full-rank system."""
    n = len(A)
    m = len(A[0])
    M = [[Fraction(A[i][j]) for j in range(m)] + [Fraction(b[i])] for i in range(n)]
    r = 0
    pivots = []
    for c in range(m):
        pr = None
        for i in range(r, n):
            if M[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(m + 1)]
        pivots.append(c)
        r += 1
        if r == n:
            break
    for i in range(r, n):
        if all(M[i][j] == 0 for j in range(m)) and M[i][m] != 0:
            raise ValueError("inconsistent rational linear system")
    if r < m:
        raise ValueError("underdetermined rational linear system")
    sol = [Fraction(0)] * m
    for i, c in enumerate(pivots):
        sol[c] = M[i][m]
    return sol


def ec_double_q(P, C):
    """Double a rational point on standard Weierstrass C=(a1,a2,a3,a4,a6)."""
    a1, a2, a3, a4, a6 = C
    x, y = P
    den = 2 * y + a1 * x + a3
    if den == 0:
        return None
    lam = (3 * x * x + 2 * a2 * x + a4 - a1 * y) / den
    nu = (-x ** 3 + a4 * x + 2 * a6 - a3 * y) / den
    x3 = lam * lam + a1 * lam - a2 - 2 * x
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def ec_add_q(P, Q, C):
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, a6 = C
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2 - a1 * x2 - a3:
            return None
        return ec_double_q(P, C)
    lam = (y2 - y1) / (x2 - x1)
    nu = (y1 * x2 - y2 * x1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def discriminant(C):
    a1, a2, a3, a4, a6 = C
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def bsgs(P, Q, a, p, r):
    """Full-range BSGS in <P> of prime order r; returns (n, group_ops)."""
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    baby_ops = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add_mod(cur, P, a, p)
        baby_ops += 1
    # giant step multiplier: -[m]P
    step = ec_mul_mod(m, P, a, p)
    neg_step = None if step is None else (step[0], (-step[1]) % p)
    gamma = Q
    giant_ops = 0
    for i in range(m + 1):
        if gamma in table:
            n = (i * m + table[gamma]) % r
            if ec_mul_mod(n, P, a, p) == Q:
                return n, baby_ops + giant_ops
        gamma = ec_add_mod(gamma, neg_step, a, p)
        giant_ops += 1
    raise ValueError("BSGS failed to recover discrete logarithm")


def lift_points(p, a, b, P, r, u, points):
    """Lift u points via exact rational linear interpolation and mod-p check."""
    lifted = [(centered(x, p), centered(y, p)) for (x, y) in points[:u]]

    # --- Modulo-p linear interpolation check ---
    if u == 4:
        # gauge a1 = 0, unknowns (a2, a3, a4, a6)
        A_mod = [[(-X * X) % p, Y % p, (-X) % p, (-1) % p] for X, Y in lifted]
        rhs_mod = [(X ** 3 - Y * Y) % p for X, Y in lifted]
        rank_mod, sol_mod = solve_linear_mod_p(A_mod, rhs_mod, p)
        expected_mod = [0, 0, a % p, b % p]
    elif u == 5:
        # unknowns (a1, a2, a3, a4, a6)
        A_mod = [[(X * Y) % p, (-X * X) % p, Y % p, (-X) % p, (-1) % p]
                 for X, Y in lifted]
        rhs_mod = [(X ** 3 - Y * Y) % p for X, Y in lifted]
        rank_mod, sol_mod = solve_linear_mod_p(A_mod, rhs_mod, p)
        expected_mod = [0, 0, 0, a % p, b % p]
    else:
        # u = 6: 6x5 overdetermined mod p, check consistency and unique solution
        A_mod = [[(X * Y) % p, (-X * X) % p, Y % p, (-X) % p, (-1) % p]
                 for X, Y in lifted]
        rhs_mod = [(X ** 3 - Y * Y) % p for X, Y in lifted]
        rank_mod, _ = solve_linear_mod_p(A_mod[:5], rhs_mod[:5], p)
        # verify all six equations hold at expected coefficients
        exp = [0, 0, 0, a % p, b % p]
        consistent_mod = all(sum(row[j] * exp[j] for j in range(5)) % p == rhs_mod[i] % p
                             for i, row in enumerate(A_mod))
        sol_mod = exp if (rank_mod == 5 and consistent_mod) else None
        expected_mod = exp

    modp_ok = (sol_mod == expected_mod)

    # --- Exact rational interpolation ---
    c3 = Fraction(1)
    if u == 4:
        # gauge a1 = 0, solve for (a2, a3, a4, a6)
        A = [[-X * X, Y, -X, -1] for X, Y in lifted]
        rhs = [X ** 3 - Y * Y for X, Y in lifted]
        sol = solve_linear_q(A, rhs)
        a1, a2, a3, a4, a6 = Fraction(0), sol[0], sol[1], sol[2], sol[3]
    elif u == 5:
        A = [[X * Y, -X * X, Y, -X, -1] for X, Y in lifted]
        rhs = [X ** 3 - Y * Y for X, Y in lifted]
        sol = solve_linear_q(A, rhs)
        a1, a2, a3, a4, a6 = sol
    else:
        # unknown leading X^3 coefficient c3
        A = [[X * Y, -X * X, Y, -X, -1, -X ** 3] for X, Y in lifted]
        rhs = [-Y * Y for X, Y in lifted]
        sol = solve_linear_q(A, rhs)
        a1, a2, a3, a4, a6, c3 = sol

    if c3 == 0:
        raise ValueError("degenerate c3 = 0 in rational interpolation")

    # Standard Weierstrass coefficients after X = c3 X', Y = c3^2 Y'
    A1 = a1 / c3
    A2 = a2 / (c3 ** 2)
    A3 = a3 / (c3 ** 2)
    A4 = a4 / (c3 ** 3)
    A6 = a6 / (c3 ** 4)
    C = (A1, A2, A3, A4, A6)

    # Transformed lifted rational points and exact on-curve check
    tpoints = [(Fraction(X) / c3, Fraction(Y) / (c3 ** 2)) for X, Y in lifted]
    on_curve = True
    for X, Y in tpoints:
        lhs = Y * Y + A1 * X * Y + A3 * Y
        rhs_val = X ** 3 + A2 * X * X + A4 * X + A6
        if lhs != rhs_val:
            on_curve = False

    # Check reduction of A1..A6 modulo p equals original (0, 0, 0, a, b)
    def red(f):
        return (f.numerator * pow(f.denominator, -1, p)) % p

    red_coeffs = [red(x) for x in C]
    reduction_ok = (red_coeffs == [0, 0, 0, a % p, b % p])
    disc = discriminant(C)
    nonzero_disc = (disc != 0)

    # Naive heights of lifted points and of [k]R_1 for k = 1..5
    point_heights = [max(frac_bits(X), frac_bits(Y)) for X, Y in tpoints]
    R = tpoints[0]
    multiple_heights = [max(frac_bits(R[0]), frac_bits(R[1]))]
    for _ in range(4):
        R = ec_add_q(R, tpoints[0], C)
        if R is None:
            break
        multiple_heights.append(max(frac_bits(R[0]), frac_bits(R[1])))

    coeff_bits = [frac_bits(x) for x in C]
    return {
        "u": u,
        "modp_rank": rank_mod,
        "modp_solution_matches_original": modp_ok,
        "on_curve_exact": on_curve,
        "reduction_mod_p_matches_original": reduction_ok,
        "rational_c3_bits": frac_bits(c3),
        "coefficient_bits": coeff_bits,
        "max_coefficient_bits": max(coeff_bits),
        "discriminant_bits": frac_bits(disc),
        "discriminant_nonzero": nonzero_disc,
        "naive_point_heights_bits": point_heights,
        "max_naive_point_height_bits": max(point_heights),
        "multiple_heights_bits_k_1_to_5": multiple_heights,
        "max_multiple_height_bits": max(multiple_heights),
    }


def main():
    rng = random.Random(SEED)
    results = []
    all_ok = True

    for (p, a, b, P, r) in CURVES:
        # 1. Certify inline curve parameters
        disc_mod = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        order = curve_order(p, a, b)
        order_ok = (order == r and is_prime(r))
        P_on_curve = ((P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0)
        rP = ec_mul_mod(r, P, a, p)
        rP_zero = (rP is None)
        curve_ok = (p > 3 and disc_mod != 0 and order_ok and P_on_curve and rP_zero)
        all_ok = all_ok and curve_ok

        points = [ec_mul_mod(j, P, a, p) for j in range(1, 7)]
        lifts = []
        for u in (4, 5, 6):
            lift = lift_points(p, a, b, P, r, u, points)
            lifts.append(lift)
            for key in ("modp_solution_matches_original", "on_curve_exact",
                        "reduction_mod_p_matches_original", "discriminant_nonzero"):
                all_ok = all_ok and lift[key]

        # 2. Full-range BSGS baseline on three seeded scalar targets
        bsgs_rows = []
        for _ in range(3):
            n = rng.randrange(1, r)
            Q = ec_mul_mod(n, P, a, p)
            recovered, ops = bsgs(P, Q, a, p, r)
            ok = (recovered == n and ec_mul_mod(recovered, P, a, p) == Q)
            all_ok = all_ok and ok
            sqrt_r = math.sqrt(r)
            bsgs_rows.append({
                "n": n,
                "recovered": recovered,
                "verified": ok,
                "group_ops": ops,
                "sqrt_r": round(sqrt_r, 3),
                "work_over_sqrt_r": round(ops / sqrt_r, 4),
            })

        results.append({
            "p": p,
            "a": a,
            "b": b,
            "P": list(P),
            "r": r,
            "curve_order": order,
            "curve_certified": curve_ok,
            "xedni_lifts": lifts,
            "bsgs_baseline": bsgs_rows,
        })

    # Compact summary for the report / automated reproduction
    summary = {}
    for row in results:
        summary[str(row["p"])] = {
            "u": [l["u"] for l in row["xedni_lifts"]],
            "max_coefficient_bits": [l["max_coefficient_bits"] for l in row["xedni_lifts"]],
            "discriminant_bits": [l["discriminant_bits"] for l in row["xedni_lifts"]],
            "max_naive_point_height_bits": [l["max_naive_point_height_bits"] for l in row["xedni_lifts"]],
            "max_multiple_height_bits": [l["max_multiple_height_bits"] for l in row["xedni_lifts"]],
            "bsgs_work_over_sqrt_r": [b["work_over_sqrt_r"] for b in row["bsgs_baseline"]],
        }

    out = {
        "ok": bool(all_ok),
        "seed": SEED,
        "curves": len(CURVES),
        "lift_rows": sum(len(r["xedni_lifts"]) for r in results),
        "bsgs_instances": sum(len(r["bsgs_baseline"]) for r in results),
        "summary": summary,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
