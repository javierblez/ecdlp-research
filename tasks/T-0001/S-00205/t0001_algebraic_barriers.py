#!/usr/bin/env python3
"""
T-0001 Reproducible Verification & Edge-Case Audit:
1. Universal Rational-Function Interpolation Lower Bounds (Theorem 1) on arbitrary
   prime-order subgroups <P> of order r on E/F_p : y^2 = x^3 + ax + b:
   - Exact minimum Riemann-Roch interpolating degree d_min in L(d*O) for:
       (a) full discrete log Phi(n) = n mod p,
       (b) LSB parity Phi(n) = n mod 2,
       (c) MSB half-interval Phi(n) = 1_{n < r/2},
       (d) random balanced Boolean predicate,
     across 30 distinct admissible curves covering three regimes:
       - 10 prime-order curves with r < p,
       - 10 prime-order curves with r > p (testing the Hasse matching correction r-1-p > 0),
       - 10 cofactor h > 1 curves with prime subgroup order r << p (confirming r-only dependence).
   - Verifies Riemann-Roch upper bound d_min <= r (and exact (r-2)-dim image of L((r-1)*O)
     via Abel-Jacobi principality of sum_{n=1}^{r-1} [n]P - (r-1)*O = 0).
2. Partial-fraction interpolation audit (Theorem 1 & Theorem 2 K-leaf tradeoff):
   - Random subsets S subset {1..r-1} at densities eps in {0.25, 0.50, 0.75, 1.00},
     verifying d_min(S) >= theoretical lower bound in 100% of trials (0 counterexamples).
3. Batched-BSGS tightness check for Theorem 2 (F_p-algebraic computation tree):
   - Verifies exact h * d_T = Theta(r) batched polynomial equality-test recovery of n = log_P(Q)
     on prime-order curves (100% verified k*P = Q).
4. Independent Checker Audit of Branch R1 Gaussian q-binomial Hilbert series [B choose m]_t
   for Newton-Waring symmetric annihilators (wt(e_k) = k) at m=2,3 and B=3..6, plus exact
   I-001/I-002 parameter & Hasse matching-bound audit.

Pure Python 3 standard library only, deterministic for fixed --seed.
Final stdout line is a single-line compact JSON object matching reproduce.expected.
"""

import argparse
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Exact Modular & Elliptic-Curve Arithmetic over F_p
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) >> 1, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) >> 1, p)
    while t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        c2 = (b * b) % p
        m, c, t, r = i, c2, (t * c2) % p, (r * b) % p
    return r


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def curve_points_and_order(a: int, b: int, p: int):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            pts.append((x, y))
            pts.append((x, p - y))
    return pts, len(pts) + 1


def largest_prime_factor(n: int) -> int:
    best = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            best = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        best = max(best, n)
    return best


def find_generator_of_order(pts, order_E: int, r: int, a: int, p: int):
    h = order_E // r
    for pt in pts:
        G = ec_mul(h, pt, a, p)
        if G is not None and ec_mul(r, G, a, p) is None:
            return G
    return None


# ---------------------------------------------------------------------------
# Exact F_p Incremental Linear Algebra for Minimum Riemann-Roch Degree d_min
# ---------------------------------------------------------------------------

def rr_basis_list(max_d: int):
    """
    Standard monomial basis of L(d*O) on y^2 = x^3 + ax + b ordered by exact pole order at O:
      deg 0: 1             -> (0, 0)
      deg 2: x             -> (1, 0)
      deg 3: y             -> (0, 1)
      deg 4: x^2           -> (2, 0)
      deg 5: x*y           -> (1, 1)
      deg 2k: x^k          -> (k, 0)
      deg 2k+1: x^{k-1}*y  -> (k-1, 1)
    Returns list of (pole_deg, i_x, j_y) for pole_deg <= max_d.
    """
    basis = [(0, 0, 0)]
    for deg in range(2, max_d + 1):
        if deg % 2 == 0:
            basis.append((deg, deg // 2, 0))
        else:
            basis.append((deg, (deg - 3) // 2, 1))
    return basis


def min_rr_interpolating_degrees(points, target_dict, p: int, max_d: int):
    """
    Given a list of affine points [(x_s, y_s)] of length m = |S| and a dict
    {name: [val_0, ..., val_{m-1}] mod p}, incrementally add basis columns of L(d*O)
    in increasing pole order and find the EXACT minimum d such that target vector
    lies in the column space of the evaluation matrix M_d over F_p!
    Uses incremental pivot elimination on columns (O(m^2 * max_d) exact F_p arithmetic).
    Also returns the exact rank of M_{d} at d = max_d - 1 and d = max_d.
    """
    m = len(points)
    basis = rr_basis_list(max_d)
    # Precompute powers of x for each point
    max_ix = max(ix for _, ix, _ in basis)
    x_pows = []
    for x, y in points:
        xp = [1] * (max_ix + 1)
        for k in range(1, max_ix + 1):
            xp[k] = (xp[k - 1] * x) % p
        x_pows.append((xp, y))

    # Maintain column-echelon basis of the subspace spanned so far:
    # pivots[row] = normalized vector (entry at `row` is 1)
    pivots = {}
    # Maintain reduced copies of each target vector!
    rem_targets = {name: [v % p for v in vec] for name, vec in target_dict.items()}
    found_deg = {name: None for name in target_dict}
    rank_at = {}

    def reduce_vec(v):
        for r_idx, pvec in pivots.items():
            c = v[r_idx]
            if c:
                for k in range(m):
                    if pvec[k]:
                        v[k] = (v[k] - c * pvec[k]) % p

    for deg, ix, jy in basis:
        # Build column vector for x^ix * y^jy
        col = [
            (x_pows[idx][0][ix] * (x_pows[idx][1] if jy else 1)) % p
            for idx in range(m)
        ]
        # Reduce col against existing pivots
        reduce_vec(col)
        # Find first nonzero entry
        piv = -1
        for k in range(m):
            if col[k] != 0:
                piv = k
                break
        if piv != -1:
            inv_c = pow(col[piv], -1, p)
            pvec = [(val * inv_c) % p for val in col]
            pivots[piv] = pvec
            # Reduce every remaining unsolved target against this new pivot
            for name, tvec in rem_targets.items():
                if found_deg[name] is not None:
                    continue
                c = tvec[piv]
                if c:
                    for k in range(m):
                        if pvec[k]:
                            tvec[k] = (tvec[k] - c * pvec[k]) % p
                if all(val == 0 for val in tvec):
                    found_deg[name] = deg
        else:
            # Check if any target was already zero (e.g. constant 0 at deg 0)
            for name, tvec in rem_targets.items():
                if found_deg[name] is None and all(val == 0 for val in tvec):
                    found_deg[name] = deg

        if deg in (max_d - 1, max_d):
            rank_at[deg] = len(pivots)

    return found_deg, rank_at


def theorem1_dlog_lower_bound(S_size: int, r: int, p: int) -> int:
    """Exact Theorem 1 lower bound for f([n]P) = n mod p on S subset {1..r-1}."""
    if S_size <= 1:
        return 0
    bad_pairs = min(S_size // 2, max(0, r - 1 - p))
    num = (S_size * (S_size - 1)) // 2 - bad_pairs
    den = 2 * ((r - 1) - (1 if r >= p + 2 else 0))
    if num <= 0:
        return 0
    lb = (num + den - 1) // den  # ceil(num / den)
    return min(r, lb)


def theorem1_fiber_lower_bound(max_fiber: int, r: int) -> int:
    """Exact Theorem 1 lower bound for any non-constant function with max fiber size V."""
    if max_fiber <= 1:
        return 0
    num = max_fiber * (max_fiber - 1)
    den = 2 * (r - 1)
    lb = (num + den - 1) // den
    return min(r, lb)


# ---------------------------------------------------------------------------
# Experiment 1: Full-Subgroup & Partial-Subset Interpolation Audit (30 Curves)
# ---------------------------------------------------------------------------

def generate_three_regime_curves(rng: random.Random):
    """
    Generate 30 distinct admissible curves E/F_p:
      - 10 prime-order curves with r < p (p in [47, 113])
      - 10 prime-order curves with r > p (testing Hasse matching r - 1 - p > 0)
      - 10 cofactor h >= 4 curves with prime subgroup order r << p (p in [191, 353], r in [23, 67])
    """
    r_lt_p, r_gt_p, cofactor_h = [], [], []
    seen = set()

    # Regimes 1 & 2: prime-order curves (r < p and r > p)
    primes_small = [p for p in range(47, 127) if is_prime(p)]
    while len(r_lt_p) < 10 or len(r_gt_p) < 10:
        p = rng.choice(primes_small)
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (p, a, b) in seen or (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        pts, N = curve_points_and_order(a, b, p)
        if N != p and is_prime(N):
            G = find_generator_of_order(pts, N, N, a, p)
            if G is None:
                continue
            if N < p and len(r_lt_p) < 10:
                seen.add((p, a, b))
                r_lt_p.append({"regime": "prime_r_lt_p", "p": p, "a": a, "b": b, "N": N, "r": N, "h": 1, "P": G})
            elif N > p and len(r_gt_p) < 10:
                seen.add((p, a, b))
                r_gt_p.append({"regime": "prime_r_gt_p", "p": p, "a": a, "b": b, "N": N, "r": N, "h": 1, "P": G})

    # Regime 3: cofactor h >= 4 curves with prime subgroup r << p
    primes_med = [p for p in range(191, 359) if is_prime(p)]
    while len(cofactor_h) < 10:
        p = rng.choice(primes_med)
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (p, a, b) in seen or (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        pts, N = curve_points_and_order(a, b, p)
        r = largest_prime_factor(N)
        h = N // r
        if h >= 4 and 29 <= r <= 89 and r != p:
            G = find_generator_of_order(pts, N, r, a, p)
            if G is not None:
                seen.add((p, a, b))
                cofactor_h.append({"regime": "cofactor_r_ll_p", "p": p, "a": a, "b": b, "N": N, "r": r, "h": h, "P": G})

    return r_lt_p + r_gt_p + cofactor_h


def run_interpolation_audit(rng: random.Random):
    curves = generate_three_regime_curves(rng)
    exact_dlog_ok = 0
    exact_lsb_ok = 0
    exact_msb_ok = 0
    exact_randbit_ok = 0
    abel_jacobi_rank_ok = 0
    surjective_at_r_ok = 0

    ratios_dlog = []
    ratios_lsb = []
    ratios_msb = []
    ratios_rand = []
    regime_stats = {}

    partial_checks = 0
    partial_passed = 0
    partial_summary = {0.25: [], 0.50: [], 0.75: [], 1.00: []}

    for idx, cv in enumerate(curves):
        p, a, r, P = cv["p"], cv["a"], cv["r"], cv["P"]
        # Generate [1]P, ..., [r-1]P
        sub_pts = []
        cur = P
        for _ in range(1, r):
            sub_pts.append(cur)
            cur = ec_add(cur, P, a, p)
        assert cur is None, "P does not have order r"

        # Full-subgroup targets on {1..r-1}
        half_r = r // 2
        rand_bits = [0] * (r - 1)
        ones_idx = set(rng.sample(range(r - 1), (r - 1) // 2))
        for i in ones_idx:
            rand_bits[i] = 1

        targets = {
            "dlog": [(n % p) for n in range(1, r)],
            "lsb": [n & 1 for n in range(1, r)],
            "msb": [1 if n <= half_r else 0 for n in range(1, r)],
            "rand_bit": rand_bits,
        }
        degs, ranks = min_rr_interpolating_degrees(sub_pts, targets, p, r)

        # Check Abel-Jacobi principality: rank(M_{r-1}) == r - 2 and rank(M_r) == r - 1
        if ranks[r - 1] == r - 2:
            abel_jacobi_rank_ok += 1
        if ranks[r] == r - 1:
            surjective_at_r_ok += 1

        # Exact single-shift lower bounds:
        # dlog (a=1): d >= ceil((r-2)/2); lsb (a=2): d >= ceil((r-3)/2);
        # msb (a=1): d >= ceil((r-3)/2); rand_bit (general fiber V=(r-1)/2): d >= ceil(V(V-1)/(2(r-1)))
        lb_dlog = (r - 2 + 1) // 2
        lb_lsb = (r - 3 + 1) // 2
        lb_msb = (r - 3 + 1) // 2
        lb_rand = theorem1_fiber_lower_bound((r - 1) // 2, r)

        if degs["dlog"] >= lb_dlog and degs["dlog"] <= r:
            exact_dlog_ok += 1
        if degs["lsb"] >= lb_lsb and degs["lsb"] <= r:
            exact_lsb_ok += 1
        if degs["msb"] >= lb_msb and degs["msb"] <= r:
            exact_msb_ok += 1
        if degs["rand_bit"] >= lb_rand and degs["rand_bit"] <= r:
            exact_randbit_ok += 1

        ratios_dlog.append(degs["dlog"] / r)
        ratios_lsb.append(degs["lsb"] / r)
        ratios_msb.append(degs["msb"] / r)
        ratios_rand.append(degs["rand_bit"] / r)

        reg = cv["regime"]
        regime_stats.setdefault(reg, []).append({
            "p": p, "r": r, "h": cv["h"],
            "d_dlog": degs["dlog"], "lb_dlog": lb_dlog,
            "d_lsb": degs["lsb"], "d_msb": degs["msb"], "d_rand": degs["rand_bit"],
        })

        # Partial-subset sweep on first 12 curves (4 per regime)
        if idx % 3 == 0:
            for eps in (0.25, 0.50, 0.75, 1.00):
                k_sub = max(4, int(round(eps * (r - 1))))
                chosen = sorted(rng.sample(range(r - 1), k_sub))
                pts_S = [sub_pts[i] for i in chosen]
                t_S = {"dlog": [((i + 1) % p) for i in chosen]}
                d_S, _ = min_rr_interpolating_degrees(pts_S, t_S, p, k_sub + 2)
                lb_S = theorem1_dlog_lower_bound(k_sub, r, p)
                partial_checks += 1
                if d_S["dlog"] is not None and d_S["dlog"] >= lb_S:
                    partial_passed += 1
                partial_summary[eps].append((d_S["dlog"] / r, lb_S / r))

    regime_out = {}
    for reg, rows in regime_stats.items():
        regime_out[reg] = {
            "curves": len(rows),
            "mean_dlog_over_r": round(sum(x["d_dlog"] / x["r"] for x in rows) / len(rows), 4),
            "mean_lsb_over_r": round(sum(x["d_lsb"] / x["r"] for x in rows) / len(rows), 4),
            "mean_msb_over_r": round(sum(x["d_msb"] / x["r"] for x in rows) / len(rows), 4),
            "mean_randbit_over_r": round(sum(x["d_rand"] / x["r"] for x in rows) / len(rows), 4),
            "min_r": min(x["r"] for x in rows),
            "max_r": max(x["r"] for x in rows),
            "max_h": max(x["h"] for x in rows),
        }

    partial_out = {}
    for eps, pairs in partial_summary.items():
        partial_out[str(eps)] = {
            "trials": len(pairs),
            "mean_emp_d_over_r": round(sum(x[0] for x in pairs) / len(pairs), 4),
            "mean_thm1_lb_over_r": round(sum(x[1] for x in pairs) / len(pairs), 4),
        }

    return {
        "total_curves_tested": len(curves),
        "exact_dlog_bound_passed": exact_dlog_ok,
        "exact_lsb_bound_passed": exact_lsb_ok,
        "exact_msb_bound_passed": exact_msb_ok,
        "exact_randbit_bound_passed": exact_randbit_ok,
        "abel_jacobi_rank_r_minus_2": abel_jacobi_rank_ok,
        "surjective_at_deg_r": surjective_at_r_ok,
        "mean_ratios_over_r": {
            "dlog": round(sum(ratios_dlog) / len(ratios_dlog), 4),
            "lsb": round(sum(ratios_lsb) / len(ratios_lsb), 4),
            "msb": round(sum(ratios_msb) / len(ratios_msb), 4),
            "rand_bit": round(sum(ratios_rand) / len(ratios_rand), 4),
        },
        "by_regime": regime_out,
        "partial_subset_checks": partial_checks,
        "partial_subset_passed": partial_passed,
        "partial_subset_summary": partial_out,
        "sample_curves": curves[:6],
    }


# ---------------------------------------------------------------------------
# Experiment 2: Batched-BSGS Tightness Verification for Theorem 2 (h * d_T = Theta(r))
# ---------------------------------------------------------------------------

def run_batched_bsgs_tightness(rng: random.Random):
    """
    Verify Theorem 2 tightness: an F_p-algebraic computation tree using batched polynomial
    equality tests T_j(Q) = prod_{i=0}^{m-1} (x(Q - [j*m]P) - x([i]P)) = 0 (curve degree
    d_T = 2*m, at most h = ceil(r/m) tests) achieves h * d_T = 2*r = Theta(r) and recovers
    k = log_P(Q) on 100% of test instances.
    """
    p = 10007
    # Find a prime-order curve over p = 10007
    curve = None
    for a in range(1, 50):
        for b in range(1, 50):
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            pts, N = curve_points_and_order(a, b, p)
            if N != p and is_prime(N):
                P = find_generator_of_order(pts, N, N, a, p)
                curve = (p, a, b, N, P)
                break
        if curve is not None:
            break

    p, a, b, r, P = curve
    m = math.isqrt(r) + 1
    # Baby-step x-coordinates
    baby_pts = []
    cur = None
    for i in range(m):
        baby_pts.append(cur)
        cur = ec_add(cur, P, a, p)
    mP = ec_mul(m, P, a, p)
    neg_mP = (mP[0], (-mP[1]) % p)

    trials = 10
    solved = 0
    total_tests = 0
    max_tests = (r + m - 1) // m
    d_T = 2 * (m - 1)  # exact curve degree of prod_{i=1}^{m-1} (x - x_i) on E (since deg(x) = 2)

    for _ in range(trials):
        secret = rng.randrange(2, r - 1)
        Q = ec_mul(secret, P, a, p)
        cur_g = Q
        found_k = None
        for j in range(max_tests):
            total_tests += 1
            if cur_g is None:
                found_k = (j * m) % r
                break
            # Evaluate batched polynomial T_j(cur_g) = prod_{i=1}^{m-1} (x(cur_g) - x([i]P)) mod p
            xg = cur_g[0]
            prod_val = 1
            for i in range(1, m):
                prod_val = (prod_val * (xg - baby_pts[i][0])) % p
            if prod_val == 0:
                # Identify exact baby step i (sign check on y)
                for i in range(1, m):
                    if baby_pts[i][0] == xg:
                        if baby_pts[i][1] == cur_g[1]:
                            found_k = (j * m + i) % r
                        else:
                            found_k = (j * m - i) % r
                        break
                break
            cur_g = ec_add(cur_g, neg_mP, a, p)
        if found_k == secret and ec_mul(found_k, P, a, p) == Q:
            solved += 1

    return {
        "p": p,
        "r": r,
        "m": m,
        "max_tests_h": max_tests,
        "test_curve_degree_dT": d_T,
        "worst_case_h_times_dT_over_r": round((max_tests * d_T) / r, 4),
        "mean_tests_used": round(total_tests / trials, 2),
        "trials": trials,
        "verified_solves": solved,
    }


# ---------------------------------------------------------------------------
# Experiment 3: Independent Checker Verification of Branch R1 Gaussian q-Binomial
#               Hilbert Series [B choose m]_t & Platform Instance Hasse Audit
# ---------------------------------------------------------------------------

def q_binomial_coeffs(B: int, m: int):
    """Exact polynomial coefficients of Gaussian q-binomial [B choose m]_t."""
    # [B choose m]_t = prod_{j=1}^m (1 - t^{B-m+j}) / (1 - t^j)
    # Build via q-Pascal recurrence: [n choose k]_t = [n-1 choose k]_t + t^{n-k} [n-1 choose k-1]_t
    dp = {(0, 0): [1]}
    for n in range(1, B + 1):
        dp[(n, 0)] = [1]
        for k in range(1, min(n, m) + 1):
            a = dp.get((n - 1, k), [0])
            b = dp.get((n - 1, k - 1), [0])
            shift = n - k
            L = max(len(a), len(b) + shift)
            c = [0] * L
            for i, v in enumerate(a):
                c[i] += v
            for i, v in enumerate(b):
                c[i + shift] += v
            dp[(n, k)] = c
    return dp[(B, m)]


def verify_r1_qbinomial_and_instances():
    """
    Independently check:
      1. For weighted variables wt(e_k) = k (k=1..m), the quotient by the leading
         complete homogeneous symmetric polynomials h_{B-m+1}, ..., h_B (degrees B-m+1..B)
         has exact Hilbert series:
             prod_{j=1}^m (1 - t^{B-m+j}) / (1 - t^j) = [B choose m]_t,
         whose degree is m*(B - m) and whose sum of coefficients is C(B, m).
         Verify edge case B = m: [m choose m]_t = 1 (degree 0, sum 1).
      2. Verify platform instances I-001..I-006 satisfy Hasse matching bound
         floor((r - 1)/p) in {0, 1} and exact Theorem 1 asymptotic ratio.
    """
    qbin_checks = []
    all_qbin_ok = True
    for m in (2, 3, 4):
        for B in range(m, m + 5):
            coeffs = q_binomial_coeffs(B, m)
            deg_ok = (len(coeffs) - 1) == m * (B - m)
            sum_ok = sum(coeffs) == math.comb(B, m)
            pal_ok = (coeffs == coeffs[::-1])
            ok = deg_ok and sum_ok and pal_ok
            if not ok:
                all_qbin_ok = False
            qbin_checks.append({
                "m": m, "B": B, "deg": len(coeffs) - 1,
                "sum_coeffs": sum(coeffs), "comb_B_m": math.comb(B, m),
                "palindromic": pal_ok,
            })

    # Platform instances I-001..I-006 Hasse audit
    instances = [
        ("I-001", 16417519, 16411033, 1),
        ("I-002", 2705429201, 676359617, 4),
        ("I-003", 754188828643, 754189915343, 1),
        ("I-004", 162565009918319, 162565010571311, 1),
        ("I-005", 63425663461821931, 63425663184480067, 1),
        ("I-006", 12620201406972129989, 3155050351689503713, 4),
    ]
    inst_audit = []
    all_inst_ok = True
    for iid, p, r, h in instances:
        q_floor = (r - 1) // p
        excess = max(0, r - 1 - p)
        hasse_bound = 2 * math.isqrt(p) + 1
        ok = (q_floor in (0, 1)) and (excess <= hasse_bound) and is_prime(p) and is_prime(r)
        if not ok:
            all_inst_ok = False
        inst_audit.append({
            "id": iid, "r_bits": r.bit_length(), "h": h,
            "floor_r_minus_1_over_p": q_floor,
            "matching_excess": excess,
            "thm1_exact_dlog_lb_bits": round(math.log2(max(1, (r - 2) // 2)), 2),
        })

    # Composite-order contrast: on an even-order subgroup <P> of order 2*m >= 12 (with T = [m]P of order 2),
    # f(Q) = x(Q) + x(Q + T) has curve degree 4 << 2*m yet satisfies H_m(Q) = f(Q + T) - f(Q) == 0 identically
    # on all affine points Q not in {O, T}, proving primality of r is strictly necessary for H_a != 0.
    comp_verified = False
    comp_info = None
    p_c = 101
    for a_c in range(1, p_c):
        b_c = 0  # (0, 0) is an explicit rational 2-torsion point T on y^2 = x^3 + a_c*x
        pts_c, N_c = curve_points_and_order(a_c, b_c, p_c)
        if N_c % 2 == 0 and N_c >= 12:
            # Find a point P_c of even order 2*m >= 12 with [m]P_c = (0, 0)
            for pt in pts_c:
                # Compute exact order of pt
                cur = pt
                ord_pt = 1
                while cur is not None:
                    cur = ec_add(cur, pt, a_c, p_c)
                    ord_pt += 1
                if ord_pt % 2 == 0 and ord_pt >= 12:
                    m_c = ord_pt // 2
                    T_c = ec_mul(m_c, pt, a_c, p_c)
                    # Verify f(Q) = x(Q) + x(Q + T_c) has f(Q + T_c) == f(Q) for all Q in <pt> \ {O, T_c}
                    ok_inv = True
                    cur = pt
                    checked_pts = 0
                    for step in range(1, ord_pt):
                        if step != m_c:
                            QT = ec_add(cur, T_c, a_c, p_c)
                            fQ = (cur[0] + QT[0]) % p_c
                            QTT = ec_add(QT, T_c, a_c, p_c)
                            fQT = (QT[0] + QTT[0]) % p_c
                            if fQ != fQT:
                                ok_inv = False
                                break
                            checked_pts += 1
                        cur = ec_add(cur, pt, a_c, p_c)
                    if ok_inv and checked_pts == ord_pt - 2:
                        comp_verified = True
                        comp_info = {
                            "p": p_c, "a": a_c, "b": b_c, "subgroup_order_2m": ord_pt,
                            "shift_m": m_c, "f_degree": 4, "points_vanishing_Hm": checked_pts,
                        }
                        break
            if comp_verified:
                break

    return {
        "qbin_cases_checked": len(qbin_checks),
        "all_qbin_exact": all_qbin_ok,
        "all_instances_hasse_ok": all_inst_ok,
        "instance_audit": inst_audit,
        "composite_order_primality_necessity_verified": comp_verified,
        "composite_contrast": comp_info,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20260001)
    args = ap.parse_args()
    t0 = time.time()
    rng = random.Random(args.seed)

    interp = run_interpolation_audit(rng)
    bsgs = run_batched_bsgs_tightness(rng)
    r1_inst = verify_r1_qbinomial_and_instances()

    elapsed_s = round(time.time() - t0, 2)
    summary = {
        "ok": (
            interp["exact_dlog_bound_passed"] == 30
            and interp["exact_lsb_bound_passed"] == 30
            and interp["exact_msb_bound_passed"] == 30
            and interp["exact_randbit_bound_passed"] == 30
            and interp["abel_jacobi_rank_r_minus_2"] == 30
            and interp["surjective_at_deg_r"] == 30
            and interp["partial_subset_passed"] == interp["partial_subset_checks"]
            and bsgs["verified_solves"] == bsgs["trials"]
            and r1_inst["all_qbin_exact"]
            and r1_inst["all_instances_hasse_ok"]
            and r1_inst["composite_order_primality_necessity_verified"]
        ),
        "curves_tested": interp["total_curves_tested"],
        "exact_bound_passes_30": [
            interp["exact_dlog_bound_passed"],
            interp["exact_lsb_bound_passed"],
            interp["exact_msb_bound_passed"],
            interp["exact_randbit_bound_passed"],
        ],
        "abel_jacobi_exact_30": interp["abel_jacobi_rank_r_minus_2"],
        "partial_subset_passed": interp["partial_subset_passed"],
        "partial_subset_checks": interp["partial_subset_checks"],
        "batched_bsgs_verified": bsgs["verified_solves"],
        "qbin_cases_verified": r1_inst["qbin_cases_checked"],
        "composite_contrast_verified": r1_inst["composite_order_primality_necessity_verified"],
        "elapsed_s": elapsed_s,
    }

    print("=== DETAILED AUDIT ===")
    print(json.dumps({
        "interpolation_audit": {k: v for k, v in interp.items() if k != "sample_curves"},
        "batched_bsgs_tightness": bsgs,
        "r1_qbinomial_and_instances": r1_inst,
    }, indent=2))
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
