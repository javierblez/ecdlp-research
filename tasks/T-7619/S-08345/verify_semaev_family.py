#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-7619:
General recursive multivariate Semaev summation polynomial family Semaev(n) = S_{n+3},
uniform per-variable degree bounds <= 2^(n+1), total-degree bounds <= (n+2)*2^(n+1),
and SemaevChain -> vanishing via ascending-power Sylvester resultant determinants.

Pure Python 3.12 stdlib only; no external dependencies; no sub-sqrt ECDLP claim.
"""

import json
import random


# ---------------------------------------------------------------------------
# Basic modular arithmetic and elliptic curve group law over F_p
# ---------------------------------------------------------------------------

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


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_curve_points(a: int, b: int, p: int):
    # Precompute quadratic residues mod p
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, []).append(y)
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs in sq:
            for y in sq[rhs]:
                pts.append((x, y))
    return pts


def select_prime_order_curves():
    """Deterministically find 5 prime-order short Weierstrass curves over primes > 1000."""
    curves = []
    candidates = [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051]
    for p in candidates:
        if len(curves) == 5:
            break
        for a in range(1, 20):
            found = False
            for b in range(1, 20):
                disc = (4 * a * a * a + 27 * b * b) % p
                if disc == 0:
                    continue
                pts = enumerate_curve_points(a, b, p)
                order = len(pts)
                if is_prime(order):
                    curves.append((p, a, b, order, pts[1:]))
                    found = True
                    break
            if found:
                break
    assert len(curves) == 5
    return curves


# ---------------------------------------------------------------------------
# Ascending-power Sylvester determinant over F_p
# ---------------------------------------------------------------------------

def s3_coeffs_mod_p(x0: int, x1: int, a: int, b: int, p: int):
    q2 = ((x0 - x1) * (x0 - x1)) % p
    q1 = (-2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) % p
    q0 = ((x0 * x1 - a) * (x0 * x1 - a) - 4 * b * (x0 + x1)) % p
    return q0, q1, q2


def eval_s3_mod_p(x0: int, x1: int, x2: int, a: int, b: int, p: int) -> int:
    q0, q1, q2 = s3_coeffs_mod_p(x0, x1, a, b, p)
    return (q0 + q1 * x2 + q2 * x2 * x2) % p


def det_mod_p(M, p: int) -> int:
    n = len(M)
    A = [row[:] for row in M]
    det = 1
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if A[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            return 0
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            det = (-det) % p
        pv = A[col][col] % p
        det = (det * pv) % p
        inv_pv = pow(pv, -1, p)
        for r in range(col + 1, n):
            if A[r][col] != 0:
                factor = (A[r][col] * inv_pv) % p
                for c in range(col + 1, n):
                    A[r][c] = (A[r][c] - factor * A[col][c]) % p
    return det


def sylv_det_mod_p(d: int, p_coeffs, q0: int, q1: int, q2: int, p: int) -> int:
    n = d + 2
    M = [[0] * n for _ in range(n)]
    for r in range(2):
        for k in range(d + 1):
            M[r][r + k] = p_coeffs[k] % p
    for s in range(d):
        r = s + 2
        M[r][s] = q0 % p
        M[r][s + 1] = q1 % p
        M[r][s + 2] = q2 % p
    return det_mod_p(M, p)


def interpolate_poly_mod_p(xs, ys, p: int):
    """Exact Lagrange interpolation over F_p returning ascending coefficient list [c0, ..., cd]."""
    k = len(xs)
    coeffs = [0] * k
    for i in range(k):
        # basis polynomial prod_{j != i} (z - xs[j]) / (xs[i] - xs[j])
        poly = [1]
        denom = 1
        xi = xs[i]
        for j in range(k):
            if i == j:
                continue
            xj = xs[j]
            denom = (denom * (xi - xj)) % p
            new_poly = [0] * (len(poly) + 1)
            for idx, c in enumerate(poly):
                new_poly[idx] = (new_poly[idx] - c * xj) % p
                new_poly[idx + 1] = (new_poly[idx + 1] + c) % p
            poly = new_poly
        scale = (ys[i] * pow(denom, -1, p)) % p
        for idx in range(k):
            coeffs[idx] = (coeffs[idx] + poly[idx] * scale) % p
    return coeffs


def eval_semaev_mod_p(n: int, xs, a: int, b: int, p: int) -> int:
    """
    Evaluate Semaev(n) = S_{n+3}(xs[0], ..., xs[n+2]) over F_p using exact recursive
    interpolation in the eliminated last variable z and the ascending-power Sylvester matrix.
    Requires p > 2^(n+1).
    """
    assert len(xs) == n + 3
    if n == 0:
        return eval_s3_mod_p(xs[0], xs[1], xs[2], a, b, p)
    d = 1 << n  # degree bound of Semaev(n - 1) in its last variable is 2^n
    # Extract univariate polynomial P(z) = Semaev(n - 1)(xs[0], ..., xs[n], z) of degree <= d
    prefix = xs[: n + 1]
    sample_z = list(range(d + 1))
    sample_y = [eval_semaev_mod_p(n - 1, prefix + [z], a, b, p) for z in sample_z]
    p_coeffs = interpolate_poly_mod_p(sample_z, sample_y, p)
    q0, q1, q2 = s3_coeffs_mod_p(xs[n + 1], xs[n + 2], a, b, p)
    return sylv_det_mod_p(d, p_coeffs, q0, q1, q2, p)


# ---------------------------------------------------------------------------
# Exact multivariate polynomial arithmetic over Z for symbolic S_3 and S_4
# ---------------------------------------------------------------------------

def poly_add(A, B):
    R = dict(A)
    for m, c in B.items():
        v = R.get(m, 0) + c
        if v == 0:
            R.pop(m, None)
        else:
            R[m] = v
    return R


def poly_sub(A, B):
    R = dict(A)
    for m, c in B.items():
        v = R.get(m, 0) - c
        if v == 0:
            R.pop(m, None)
        else:
            R[m] = v
    return R


def poly_mul(A, B):
    if not A or not B:
        return {}
    R = {}
    for m1, c1 in A.items():
        for m2, c2 in B.items():
            m = tuple(e1 + e2 for e1, e2 in zip(m1, m2))
            v = R.get(m, 0) + c1 * c2
            if v == 0:
                R.pop(m, None)
            else:
                R[m] = v
    return R


def poly_const(c: int, nvars: int):
    return {} if c == 0 else {(0,) * nvars: c}


def poly_var(idx: int, nvars: int):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): 1}


def poly_degrees(P, nvars: int):
    if not P:
        return [0] * nvars, 0
    per_var = [max(m[i] for m in P) for i in range(nvars)]
    total = max(sum(m) for m in P)
    return per_var, total


def poly_s3_coeffs_Z(i: int, j: int, a: int, b: int, nvars: int):
    xi = poly_var(i, nvars)
    xj = poly_var(j, nvars)
    ca = poly_const(a, nvars)
    c2 = poly_const(2, nvars)
    c2b = poly_const(2 * b, nvars)
    c4b = poly_const(4 * b, nvars)
    diff = poly_sub(xi, xj)
    q2 = poly_mul(diff, diff)
    s_ij = poly_add(xi, xj)
    p_ij = poly_mul(xi, xj)
    q1 = poly_sub({}, poly_mul(c2, poly_add(poly_mul(s_ij, poly_add(p_ij, ca)), c2b)))
    p_ij_a = poly_sub(p_ij, ca)
    q0 = poly_sub(poly_mul(p_ij_a, p_ij_a), poly_mul(c4b, s_ij))
    return q0, q1, q2


def poly_det_4x4(M):
    """Exact 4x4 determinant over Z[x0, x1, x2, x3] via cofactor expansion."""
    def det3(A):
        t0 = poly_mul(A[0][0], poly_sub(poly_mul(A[1][1], A[2][2]), poly_mul(A[1][2], A[2][1])))
        t1 = poly_mul(A[0][1], poly_sub(poly_mul(A[1][0], A[2][2]), poly_mul(A[1][2], A[2][0])))
        t2 = poly_mul(A[0][2], poly_sub(poly_mul(A[1][0], A[2][1]), poly_mul(A[1][1], A[2][0])))
        return poly_add(poly_sub(t0, t1), t2)

    res = {}
    for c in range(4):
        if not M[0][c]:
            continue
        sub = [[M[r][j] for j in range(4) if j != c] for r in range(1, 4)]
        term = poly_mul(M[0][c], det3(sub))
        res = poly_add(res, term) if c % 2 == 0 else poly_sub(res, term)
    return res


def check_exact_symbolic_Z():
    a, b = 2, 3
    # S_3 over Z[x0, x1, x2]
    q0, q1, q2 = poly_s3_coeffs_Z(0, 1, a, b, 3)
    x2 = poly_var(2, 3)
    s3 = poly_add(poly_add(poly_mul(q2, poly_mul(x2, x2)), poly_mul(q1, x2)), q0)
    s3_var_deg, s3_tot_deg = poly_degrees(s3, 3)

    # Verify S_3 permutation symmetry
    s3_swap01 = {(m[1], m[0], m[2]): c for m, c in s3.items()}
    s3_swap12 = {(m[0], m[2], m[1]): c for m, c in s3.items()}
    s3_symmetric = (s3 == s3_swap01) and (s3 == s3_swap12)

    # S_4 over Z[x0, x1, x2, x3] via 4x4 ascending-power Sylvester matrix
    p0, p1, p2 = poly_s3_coeffs_Z(0, 1, a, b, 4)
    r0, r1, r2 = poly_s3_coeffs_Z(2, 3, a, b, 4)
    Z0 = {}
    M4 = [
        [p0, p1, p2, Z0],
        [Z0, p0, p1, p2],
        [r0, r1, r2, Z0],
        [Z0, r0, r1, r2],
    ]
    s4 = poly_det_4x4(M4)
    s4_var_deg, s4_tot_deg = poly_degrees(s4, 4)
    return {
        "s3_per_var_deg": s3_var_deg,
        "s3_total_deg": s3_tot_deg,
        "s3_symmetric": s3_symmetric,
        "s4_per_var_deg": s4_var_deg,
        "s4_total_deg": s4_tot_deg,
        "s4_monomials": len(s4),
    }


def poly_degree_of_list(coeffs):
    for i in range(len(coeffs) - 1, -1, -1):
        if coeffs[i] != 0:
            return i
    return 0


def check_higher_level_degrees_mod_p(p: int, a: int, b: int):
    """
    Check univariate per-variable degrees and generic affine-line total degree of
    Semaev(n) for n = 0, 1, 2, 3 (S_3, S_4, S_5, S_6) over F_p via exact interpolation
    with strictly more evaluation points than the proven upper bound.
    """
    rng = random.Random(761901)
    summary = {}
    for n in range(4):
        m = n + 3
        var_bound = 1 << (n + 1)
        tot_bound = (n + 2) * (1 << (n + 1))

        # Per-variable degree: fix all other coordinates to deterministic scalars in F_p,
        # interpolate in variable i using var_bound + 3 points (checking higher coeffs vanish).
        obs_var_degs = []
        base_pt = [rng.randrange(p) for _ in range(m)]
        for i in range(m):
            pts_t = list(range(var_bound + 3))
            vals = []
            for t in pts_t:
                xs = base_pt[:]
                xs[i] = t
                vals.append(eval_semaev_mod_p(n, xs, a, b, p))
            coeffs = interpolate_poly_mod_p(pts_t, vals, p)
            obs_var_degs.append(poly_degree_of_list(coeffs))

        # Total degree along a generic affine line xs(t) = c * t + d using tot_bound + 3 points
        slopes = [rng.randrange(1, p) for _ in range(m)]
        shifts = [rng.randrange(p) for _ in range(m)]
        pts_t = list(range(tot_bound + 3))
        vals = []
        for t in pts_t:
            xs = [(slopes[i] * t + shifts[i]) % p for i in range(m)]
            vals.append(eval_semaev_mod_p(n, xs, a, b, p))
        line_coeffs = interpolate_poly_mod_p(pts_t, vals, p)
        obs_tot_deg = poly_degree_of_list(line_coeffs)

        assert all(d <= var_bound for d in obs_var_degs)
        assert obs_tot_deg <= tot_bound
        summary[f"S{m}"] = {
            "var_bound": var_bound,
            "obs_var_degs": obs_var_degs,
            "total_bound": tot_bound,
            "obs_line_total_deg": obs_tot_deg,
        }
    return summary


def check_semaev_chains(curves):
    """
    Verify SemaevChain -> Semaev(n) = 0 on synthetic prime-order curves for
    n = 0 (S_3), n = 1 (S_4), n = 2 (S_5), and n = 3 (S_6), plus random non-chain tuples.
    """
    rng = random.Random(761902)
    counts = {
        "S3": {"valid_tested": 0, "valid_zero": 0, "chain_verified": 0, "rand_tested": 0, "rand_nonzero": 0},
        "S4": {"valid_tested": 0, "valid_zero": 0, "chain_verified": 0, "rand_tested": 0, "rand_nonzero": 0},
        "S5": {"valid_tested": 0, "valid_zero": 0, "chain_verified": 0, "rand_tested": 0, "rand_nonzero": 0},
        "S6": {"valid_tested": 0, "valid_zero": 0, "chain_verified": 0, "rand_tested": 0, "rand_nonzero": 0},
    }
    trials_per_curve = {0: 40, 1: 30, 2: 12, 3: 4}

    for p, a, b, order, affine_pts in curves:
        for n, num_trials in trials_per_curve.items():
            m = n + 3
            key = f"S{m}"
            made = 0
            while made < num_trials:
                chosen = [rng.choice(affine_pts) for _ in range(m - 1)]
                # Partial sums must stay non-identity so every intermediate x-coord is affine
                acc = chosen[0]
                intermediates = []
                ok = True
                for idx in range(1, m - 1):
                    acc = ec_add(acc, chosen[idx], a, p)
                    if acc is None:
                        ok = False
                        break
                    if idx < m - 2:
                        intermediates.append(acc[0])
                if not ok:
                    continue
                last_pt = ec_neg(acc, p)
                if last_pt is None:
                    continue
                pts = chosen + [last_pt]
                xs = [pt[0] for pt in pts]

                # Verify explicit SemaevChain predicate:
                # Base step: S3(x0, x1, z_1) = 0 (or S3(x0, x1, x2) = 0 if n = 0)
                if n == 0:
                    chain_ok = (eval_s3_mod_p(xs[0], xs[1], xs[2], a, b, p) == 0)
                else:
                    # Wait: our recursion pairs (x_0..x_{n+1}, z) with (x_{n+2}, x_{n+3}, z).
                    # Specifically:
                    # n=1 (S4): z = x(P0+P1) = x(-(P2+P3)), S3(x0,x1,z)=0 and S3(x2,x3,z)=0.
                    # n=2 (S5): z2 = x(P0+P1+P2) = x(-(P3+P4)), z1 = x(P0+P1):
                    #   S3(x0,x1,z1)=0, S3(x2,z2,z1)=0, S3(x3,x4,z2)=0!
                    # Notice at each step k from top down:
                    #   z_top = x(-(P_{m-2} + P_{m-1})) = x(P_0 + ... + P_{m-3}),
                    #   which is literally intermediates[-1]!
                    # Wait: check recursive SemaevChain(k) on (x_0, ..., x_{k+1}, z_{k+1}):
                    #   At k = n: z_n = x(P_0 + ... + P_{n+1}) = x(-(P_{n+2} + P_{n+3})),
                    #     so S3(x_{n+2}, x_{n+3}, z_n) = 0.
                    #   At k = n-1: tuple is (x_0, ..., x_n, x_{n+1}, z_n) where
                    #     P_0 + ... + P_{n+1} + (-Q_n) = O with Q_n = P_0 + ... + P_{n+1},
                    #     so intermediate is z_{n-1} = x(P_0 + ... + P_n) = x(-(P_{n+1} - Q_n))!
                    #     And S3(x_{n+1}, z_n, z_{n-1}) = 0!
                    chain_ok = True
                    # Verify every link in the recursive chain from bottom to top:
                    # Link 0: S3(x0, x1, intermediates[0]) = 0
                    if eval_s3_mod_p(xs[0], xs[1], intermediates[0], a, b, p) != 0:
                        chain_ok = False
                    # Intermediate links j = 1 .. n - 1:
                    # S3(x_{j+1}, intermediates[j], intermediates[j-1]) = 0
                    for j in range(1, n):
                        if eval_s3_mod_p(xs[j + 1], intermediates[j], intermediates[j - 1], a, b, p) != 0:
                            chain_ok = False
                    # Top link: S3(x_{n+1}, x_{n+2}, intermediates[n - 1]) = 0
                    if eval_s3_mod_p(xs[n + 1], xs[n + 2], intermediates[n - 1], a, b, p) != 0:
                        chain_ok = False

                val = eval_semaev_mod_p(n, xs, a, b, p)
                counts[key]["valid_tested"] += 1
                if chain_ok:
                    counts[key]["chain_verified"] += 1
                if val == 0:
                    counts[key]["valid_zero"] += 1
                made += 1

            # Random non-summing control tuples
            for _ in range(num_trials):
                xs = [rng.randrange(p) for _ in range(m)]
                val = eval_semaev_mod_p(n, xs, a, b, p)
                counts[key]["rand_tested"] += 1
                if val != 0:
                    counts[key]["rand_nonzero"] += 1

    return counts


def main():
    curves = select_prime_order_curves()
    sym_z = check_exact_symbolic_Z()
    p0, a0, b0, _, _ = curves[0]
    deg_checks = check_higher_level_degrees_mod_p(p0, a0, b0)
    chain_counts = check_semaev_chains(curves)

    all_passed = (
        sym_z["s3_symmetric"]
        and sym_z["s3_per_var_deg"] == [2, 2, 2]
        and sym_z["s3_total_deg"] == 4
        and sym_z["s4_per_var_deg"] == [4, 4, 4, 4]
        and sym_z["s4_total_deg"] <= 12
        and all(
            c["valid_zero"] == c["valid_tested"] and c["chain_verified"] == c["valid_tested"]
            for c in chain_counts.values()
        )
    )

    result = {
        "task": "T-7619",
        "curves": [[p, a, b, order] for p, a, b, order, _ in curves],
        "symbolic_Z": sym_z,
        "degree_bounds_mod_p": deg_checks,
        "chain_vanishing": chain_counts,
        "all_checks_passed": all_passed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
