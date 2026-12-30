#!/usr/bin/env python3
"""
T-10395: Deterministic pure-stdlib reproduction of the toy planar projective
conic-Veronese reduction of prime-field ECDLP to Problem L
(Mahalanobis-Mallick, arXiv:1703.07544).

Fixed toy parameters:
  n' = 2, k = 3 n' = 6, l = 6, s = 5 P-rows, t = 7 Q-rows (12 rows total),
  conic Veronese row: [x^2, x*y, x, y^2, y, 1] mod p.

The script certifies two prime-order non-anomalous short-Weierstrass curves
over prime fields p in [127, 1009], runs the 12-row Veronese construction,
searches all C(12,6)=924 six-row supports for singular 6x6 minors with at
least one P row and one Q row, verifies the selected six points sum to O by
elliptic addition, and recovers w = (sum r_i)/(sum r'_j) mod r without using
the hidden log inside the solver.  It also records accidental P/Q row
collisions and the paper's heuristic whole-pass probability arithmetic.
"""

import itertools
import json
import math

# ---------------------------------------------------------------------------
# Integer / finite-field / elliptic-curve utilities (Python stdlib only)
# ---------------------------------------------------------------------------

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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def exact_curve_order(p, a, b):
    """Exact #E(F_p) by counting y solutions with the Legendre symbol."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def discriminant(p, a, b):
    return (4 * a * a * a + 27 * b * b) % p


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p, a, b):
    """Affine short-Weierstrass addition; None denotes O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a, b):
    """Double-and-add scalar multiplication; k is used unreduced."""
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a, b)
    R = None
    B = P
    while k > 0:
        if k & 1:
            R = ec_add(R, B, p, a, b)
        B = ec_add(B, B, p, a, b)
        k >>= 1
    return R


def find_generator(p, a, b, r):
    """First non-O affine point; r prime implies it generates E(F_p)."""
    for x in range(1, p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            y = 0
        elif legendre(rhs, p) == 1:
            y = None
            for yy in range(1, p):
                if yy * yy % p == rhs:
                    y = yy
                    break
            if y is None:
                continue
        else:
            continue
        P = (x, y)
        if ec_mul(r, P, p, a, b) is None:
            return P
    raise RuntimeError("no generator found")


# ---------------------------------------------------------------------------
# Conic Veronese rows and modular linear algebra
# ---------------------------------------------------------------------------

def veronese_row(P, p):
    """Degree-2 conic Veronese row at affine point (x,y), z=1."""
    x, y = P
    return [
        (x * x) % p,
        (x * y) % p,
        x % p,
        (y * y) % p,
        y % p,
        1,
    ]


def rref_mod(mat, p):
    """Return (RREF matrix, pivot columns) over F_p."""
    M = [[v % p for v in row] for row in mat]
    m = len(M)
    n = len(M[0]) if m else 0
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(v * inv) % p for v in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % p for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return M, pivots


def rank_mod(mat, p):
    return len(rref_mod(mat, p)[1])


def nullspace_basis(mat, p):
    """Basis of {v : mat * v = 0} over F_p."""
    R, pivots = rref_mod(mat, p)
    n = len(mat[0]) if mat else 0
    pivot_set = set(pivots)
    free_cols = [c for c in range(n) if c not in pivot_set]
    basis = []
    for f in free_cols:
        v = [0] * n
        v[f] = 1
        for row_idx, pc in enumerate(pivots):
            v[pc] = (-R[row_idx][f]) % p
        basis.append(v)
    return basis


# ---------------------------------------------------------------------------
# Deterministic SplitMix64 PRNG (no dependence on Python's random state)
# ---------------------------------------------------------------------------

MASK64 = (1 << 64) - 1


class SplitMix64:
    def __init__(self, seed):
        self.state = seed & MASK64

    def next_u64(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def randint(self, lo, hi):
        return lo + (self.next_u64() % (hi - lo + 1))


def choose_coefficients(rng, r, count):
    """Distinct coefficients in [2, r-2] modulo prime r."""
    out = []
    seen = set()
    while len(out) < count:
        v = rng.randint(2, r - 2)
        if v not in seen:
            seen.add(v)
            out.append(v)
    return out


# ---------------------------------------------------------------------------
# One Problem-L pass and the pass loop
# ---------------------------------------------------------------------------

def problem_L_pass(p, a, b, r, P, Q, ri, rpj):
    """
    Build the 12x6 Veronese matrix and solve tiny Problem L by exhaustive
    6-row support search.  This function never receives the hidden log.
    """
    ppts = [ec_mul(k, P, p, a, b) for k in ri]
    qpts = [ec_mul((-k) % r, Q, p, a, b) for k in rpj]
    pts = ppts + qpts
    rows = [veronese_row(pt, p) for pt in pts]

    # Accidental P/Q row collisions: identical points or opposite points.
    same_collisions = []
    opposite_collisions = []
    for i in range(5):
        for j in range(5, 12):
            if pts[i] == pts[j]:
                same_collisions.append((i, j))
            elif ec_add(pts[i], pts[j], p, a, b) is None:
                opposite_collisions.append((i, j))

    rank12 = rank_mod(rows, p)
    total_combinations = 0
    pure_subsets = 0
    mixed_subsets = 0
    singular_total = 0
    singular_mixed = 0
    equivalence_mismatches = 0
    candidates = []

    for comb in itertools.combinations(range(12), 6):
        total_combinations += 1
        is_mixed = any(i < 5 for i in comb) and any(i >= 5 for i in comb)
        if is_mixed:
            mixed_subsets += 1
        else:
            pure_subsets += 1
        sub_rows = [rows[i] for i in comb]
        rank_sub = rank_mod(sub_rows, p)
        is_singular = rank_sub < 6
        if is_singular:
            singular_total += 1
            if is_mixed:
                singular_mixed += 1

        # Sum of the six selected points by elliptic addition.
        S = None
        for i in comb:
            S = ec_add(S, pts[i], p, a, b)
        sum_is_O = S is None

        # In a collision-free pass, six distinct points on E satisfy the
        # conic-Veronese determinant iff their sum is O.
        if not same_collisions and not opposite_collisions:
            if is_singular != sum_is_O:
                equivalence_mismatches += 1

        if is_singular and is_mixed and sum_is_O:
            A = sum(ri[i] for i in comb if i < 5) % r
            B = sum(rpj[i - 5] for i in comb if i >= 5) % r
            if B != 0 and A != 0 and rank_sub == 5:
                # Left-kernel vector v (length 12) supported on comb.
                At = [[sub_rows[col][row] for col in range(6)] for row in range(6)]
                ns = nullspace_basis(At, p)
                if len(ns) == 1 and all(val != 0 for val in ns[0]):
                    c = ns[0]
                    v = [0] * 12
                    for idx, row_idx in enumerate(comb):
                        v[row_idx] = c[idx]
                    candidates.append({
                        "comb": comb,
                        "rank_sub": rank_sub,
                        "A": A,
                        "B": B,
                        "v": v,
                    })

    # Sort candidates deterministically by support tuple already in lex order.
    return {
        "ppts": ppts,
        "qpts": qpts,
        "pts": pts,
        "rows": rows,
        "same_collisions": same_collisions,
        "opposite_collisions": opposite_collisions,
        "rank12": rank12,
        "left_kernel_dim": 12 - rank12,
        "total_combinations": total_combinations,
        "pure_subsets": pure_subsets,
        "mixed_subsets": mixed_subsets,
        "singular_total": singular_total,
        "singular_mixed": singular_mixed,
        "equivalence_mismatches": equivalence_mismatches,
        "candidates": candidates,
    }


def solve_curve(label, p, a, b, w_true, base_seed):
    """Certify the curve and run deterministic passes until a clean recovery."""
    violations = 0
    r = exact_curve_order(p, a, b)
    disc = discriminant(p, a, b)

    checks = {
        "p_prime": is_prime(p),
        "p_in_range": 127 <= p <= 1009,
        "discriminant_nonzero": disc != 0,
        "r_prime": is_prime(r),
        "r_neq_p_non_anomalous": r != p,
        "r_gt_2": r > 2,
    }
    for v in checks.values():
        if not v:
            violations += 1

    P = find_generator(p, a, b, r)
    Q = ec_mul(w_true, P, p, a, b)
    rP_unreduced = ec_mul(r, P, p, a, b)  # integer r, not reduced
    rQ_unreduced = ec_mul(r, Q, p, a, b)

    checks.update({
        "P_on_curve": on_curve(P, p, a, b),
        "Q_on_curve": on_curve(Q, p, a, b),
        "P_nonzero": P is not None,
        "Q_nonzero": Q is not None,
        "unreduced_rP_is_O": rP_unreduced is None,
        "unreduced_rQ_is_O": rQ_unreduced is None,
        "Q_equals_wP": ec_mul(w_true, P, p, a, b) == Q,
    })
    for v in checks.values():
        if not v:
            violations += 1

    pass_logs = []
    collision_same_total = 0
    collision_opposite_total = 0
    collision_direct_checks = 0
    collision_direct_matches = 0
    collision_pass_count = 0
    successful_pass = None
    selected = None

    MAX_PASSES = 64
    for pass_no in range(1, MAX_PASSES + 1):
        seed = (base_seed ^ ((p * 1000003) & MASK64) ^ ((pass_no * 7919) & MASK64)) & MASK64
        rng = SplitMix64(seed)
        ri = choose_coefficients(rng, r, 5)
        rpj = choose_coefficients(rng, r, 7)
        res = problem_L_pass(p, a, b, r, P, Q, ri, rpj)

        # Check accidental collisions: each yields a direct log candidate
        # verified by scalar multiplication (without consulting w_true).
        same = res["same_collisions"]
        opp = res["opposite_collisions"]
        collision_same_total += len(same)
        collision_opposite_total += len(opp)
        collision_direct_matches_this_pass = 0
        for (i, j) in same:
            w_col = (-ri[i]) * pow(rpj[j - 5], -1, r) % r
            collision_direct_checks += 1
            if ec_mul(w_col, P, p, a, b) == Q:
                collision_direct_matches += 1
                collision_direct_matches_this_pass += 1
        for (i, j) in opp:
            w_col = ri[i] * pow(rpj[j - 5], -1, r) % r
            collision_direct_checks += 1
            if ec_mul(w_col, P, p, a, b) == Q:
                collision_direct_matches += 1
                collision_direct_matches_this_pass += 1

        has_collision = bool(same or opp)
        if has_collision:
            collision_pass_count += 1
        clean = not has_collision

        if clean:
            if res["equivalence_mismatches"] != 0:
                violations += res["equivalence_mismatches"]

        log = {
            "pass": pass_no,
            "known_ri": ri,
            "known_rpj": rpj,
            "same_collisions": len(same),
            "opposite_collisions": len(opp),
            "collision_direct_matches": collision_direct_matches_this_pass,
            "rank12": res["rank12"],
            "left_kernel_dim": res["left_kernel_dim"],
            "total_combinations": res["total_combinations"],
            "mixed_subsets": res["mixed_subsets"],
            "pure_subsets": res["pure_subsets"],
            "singular_total": res["singular_total"],
            "singular_mixed": res["singular_mixed"],
            "equivalence_mismatches": res["equivalence_mismatches"],
            "valid_candidates": len(res["candidates"]),
            "clean_pass": clean,
        }
        pass_logs.append(log)

        if clean and res["candidates"]:
            successful_pass = pass_no
            selected = res["candidates"][0]
            selected.update({
                "ri": ri,
                "rpj": rpj,
                "pts": res["pts"],
                "rows": res["rows"],
                "rank12": res["rank12"],
                "left_kernel_dim": res["left_kernel_dim"],
            })
            break

    if selected is None:
        violations += 1
        raise RuntimeError("no clean Problem-L pass found")

    comb = selected["comb"]
    pts = selected["pts"]
    rows = selected["rows"]

    # Independent verification of the selected six-point relation.
    S = None
    for i in comb:
        S = ec_add(S, pts[i], p, a, b)
    sum_is_O = S is None
    A = selected["A"]
    B = selected["B"]
    w_recovered = (A * pow(B, -1, r)) % r
    Q_equals_wP = ec_mul(w_recovered, P, p, a, b) == Q
    AP_equals_BQ = ec_mul(A, P, p, a, b) == ec_mul(B, Q, p, a, b)

    # Matrix-vector left-kernel check M^T v = 0 for the zero-pattern vector.
    v = selected["v"]
    Mtv = []
    for col in range(6):
        val = 0
        for idx in range(12):
            val = (val + v[idx] * rows[idx][col]) % p
        Mtv.append(val)
    left_kernel_ok = all(val == 0 for val in Mtv)
    v_zeros = sum(1 for val in v if val == 0)
    v_nonzeros_on_support = all(v[comb[k]] != 0 for k in range(6))

    sel_checks = {
        "selected_support_size_6": len(comb) == 6,
        "selected_has_P_and_Q": any(i < 5 for i in comb) and any(i >= 5 for i in comb),
        "selected_minor_singular": rank_mod([rows[i] for i in comb], p) < 6,
        "selected_six_points_sum_O": sum_is_O,
        "selected_A_nonzero": A % r != 0,
        "selected_B_nonzero": B % r != 0,
        "recovered_log_matches_Q": Q_equals_wP,
        "AP_equals_BQ_relation": AP_equals_BQ,
        "left_kernel_vector_annihilates_M": left_kernel_ok,
        "left_kernel_zero_pattern_has_6_zeros": v_zeros == 6,
        "left_kernel_nonzero_on_support": v_nonzeros_on_support,
        "recovered_equals_hidden_w": w_recovered == w_true,
    }
    for ok in sel_checks.values():
        if not ok:
            violations += 1

    if collision_direct_checks != collision_direct_matches:
        violations += collision_direct_checks - collision_direct_matches

    # Heuristic naive subset-search cost for this curve.
    total_checks_once = 924
    mixed_once = 917
    expected_singular_mixed = mixed_once / r
    heuristic_pass_success = 1.0 - math.exp(-mixed_once / r)
    naive_expected_checks = total_checks_once / (mixed_once / r)
    actual_total_checks = total_checks_once * successful_pass
    actual_check_ratio_to_r = actual_total_checks / r
    naive_expected_checks_ratio_to_r = naive_expected_checks / r

    summary = {
        "label": label,
        "p": p,
        "a": a,
        "b": b,
        "discriminant": disc,
        "r": r,
        "r_is_prime": checks["r_prime"],
        "non_anomalous_r_neq_p": checks["r_neq_p_non_anomalous"],
        "P": P,
        "Q": Q,
        "w_true": w_true,
        "unreduced_rP_is_O": checks["unreduced_rP_is_O"],
        "unreduced_rQ_is_O": checks["unreduced_rQ_is_O"],
        "certification_checks": checks,
        "passes_used": successful_pass,
        "pass_logs": pass_logs,
        "collision_passes_skipped": collision_pass_count,
        "collision_same_total": collision_same_total,
        "collision_opposite_total": collision_opposite_total,
        "collision_direct_checks": collision_direct_checks,
        "collision_direct_matches": collision_direct_matches,
        "successful_pass": pass_logs[-1],
        "selected_support": list(comb),
        "selected_A": A,
        "selected_B": B,
        "selected_points": [pts[i] for i in comb],
        "selected_forms": [("P" if i < 5 else "Q") for i in comb],
        "selected_rank": selected["rank_sub"],
        "selected_initially_singular_minor": True,
        "selected_six_points_sum_O": sum_is_O,
        "left_kernel_matrix_vector_zero": left_kernel_ok,
        "left_kernel_vector_zeros": v_zeros,
        "left_kernel_vector": v,
        "w_recovered": w_recovered,
        "recovered_equals_hidden_w": w_recovered == w_true,
        "selected_checks": sel_checks,
        "subset_checks_per_pass": total_checks_once,
        "mixed_subsets_per_pass": mixed_once,
        "pure_Q_subsets_per_pass": 7,
        "expected_singular_mixed_subsets": expected_singular_mixed,
        "heuristic_pass_success_prob": heuristic_pass_success,
        "naive_expected_subset_checks": naive_expected_checks,
        "naive_expected_checks_over_r": naive_expected_checks_ratio_to_r,
        "actual_total_subset_checks": actual_total_checks,
        "actual_checks_over_r": actual_check_ratio_to_r,
        "violations": violations,
    }
    return summary


# ---------------------------------------------------------------------------
# Main reproduction
# ---------------------------------------------------------------------------

def main():
    # Two certified non-anomalous prime-order curves, p in [127, 1009].
    # C1: E1/F_127: y^2 = x^3 + x + 7, #E1 = 109 (prime, 109 != 127).
    # C2: E2/F_1009: y^2 = x^3 + 11,   #E2 = 967 (prime, 967 != 1009).
    curves_spec = [
        ("C1", 127, 1, 7, 51, 0x123456789ABCE0E),
        ("C2", 1009, 0, 11, 779, 0x123456789ABCE0E),
    ]

    c1 = solve_curve(*curves_spec[0])
    c2 = solve_curve(*curves_spec[1])
    violations = c1["violations"] + c2["violations"]

    # Paper's heuristic whole-pass model arithmetic only:
    # probability ~ 0.6 * (ln n)^2 / n for group order n ~ 2^256.
    n_256 = float(1 << 256)
    ln_n = math.log(n_256)
    model_prob_256 = 0.6 * (ln_n ** 2) / n_256
    model_expected_passes_256 = 1.0 / model_prob_256
    model_log2_expected_passes_256 = math.log2(model_expected_passes_256)
    rho_log2_256 = 128.0
    model_vs_rho_bits = model_log2_expected_passes_256 - rho_log2_256

    # Sanity check the stated approximation ~2^241.8.
    model_expected_passes_approx_2_241_8 = (
        abs(model_log2_expected_passes_256 - 241.8) < 0.05
    )
    if not model_expected_passes_approx_2_241_8:
        violations += 1

    # Flat, timing-free result JSON (all top-level values are primitives).
    flat = {
        "ok": violations == 0,
        "violations": violations,
        "curves_certified": 2,
        "toy_n_prime": 2,
        "toy_k": 6,
        "toy_l": 6,
        "toy_s_P_rows": 5,
        "toy_t_Q_rows": 7,
        "toy_total_rows": 12,
        "toy_veronese_row": "[x^2, x*y, x, y^2, y, 1]",
        "toy_C_12_6": 924,
        "toy_mixed_subsets": 917,
        "toy_pure_Q_subsets": 7,
        "curve1_p": c1["p"],
        "curve1_a": c1["a"],
        "curve1_b": c1["b"],
        "curve1_r": c1["r"],
        "curve1_r_prime": c1["r_is_prime"],
        "curve1_non_anomalous": c1["non_anomalous_r_neq_p"],
        "curve1_unreduced_rP_is_O": c1["unreduced_rP_is_O"],
        "curve1_passes_used": c1["passes_used"],
        "curve1_subset_checks_per_pass": c1["subset_checks_per_pass"],
        "curve1_actual_total_subset_checks": c1["actual_total_subset_checks"],
        "curve1_naive_checks_over_r": round(c1["naive_expected_checks_over_r"], 6),
        "curve1_actual_checks_over_r": round(c1["actual_checks_over_r"], 6),
        "curve1_heuristic_pass_success_prob": round(c1["heuristic_pass_success_prob"], 6),
        "curve1_selected_support": "".join(str(i) + "," for i in c1["selected_support"]).rstrip(","),
        "curve1_selected_six_points_sum_O": c1["selected_six_points_sum_O"],
        "curve1_selected_minor_singular": True,
        "curve1_left_kernel_ok": c1["left_kernel_matrix_vector_zero"],
        "curve1_left_kernel_zeros": c1["left_kernel_vector_zeros"],
        "curve1_w_recovered": c1["w_recovered"],
        "curve1_w_matches_hidden": c1["recovered_equals_hidden_w"],
        "curve1_collision_passes_skipped": c1["collision_passes_skipped"],
        "curve1_same_point_collisions": c1["collision_same_total"],
        "curve1_opposite_point_collisions": c1["collision_opposite_total"],
        "curve1_collision_direct_matches": c1["collision_direct_matches"],
        "curve2_p": c2["p"],
        "curve2_a": c2["a"],
        "curve2_b": c2["b"],
        "curve2_r": c2["r"],
        "curve2_r_prime": c2["r_is_prime"],
        "curve2_non_anomalous": c2["non_anomalous_r_neq_p"],
        "curve2_unreduced_rP_is_O": c2["unreduced_rP_is_O"],
        "curve2_passes_used": c2["passes_used"],
        "curve2_subset_checks_per_pass": c2["subset_checks_per_pass"],
        "curve2_actual_total_subset_checks": c2["actual_total_subset_checks"],
        "curve2_naive_checks_over_r": round(c2["naive_expected_checks_over_r"], 6),
        "curve2_actual_checks_over_r": round(c2["actual_checks_over_r"], 6),
        "curve2_heuristic_pass_success_prob": round(c2["heuristic_pass_success_prob"], 6),
        "curve2_selected_support": "".join(str(i) + "," for i in c2["selected_support"]).rstrip(","),
        "curve2_selected_six_points_sum_O": c2["selected_six_points_sum_O"],
        "curve2_selected_minor_singular": True,
        "curve2_left_kernel_ok": c2["left_kernel_matrix_vector_zero"],
        "curve2_left_kernel_zeros": c2["left_kernel_vector_zeros"],
        "curve2_w_recovered": c2["w_recovered"],
        "curve2_w_matches_hidden": c2["recovered_equals_hidden_w"],
        "curve2_collision_passes_skipped": c2["collision_passes_skipped"],
        "curve2_same_point_collisions": c2["collision_same_total"],
        "curve2_opposite_point_collisions": c2["collision_opposite_total"],
        "curve2_collision_direct_matches": c2["collision_direct_matches"],
        "model_success_prob_256bit": model_prob_256,
        "model_expected_passes_256bit_log2": round(model_log2_expected_passes_256, 6),
        "model_expected_passes_256bit_is_2pow241_8": model_expected_passes_approx_2_241_8,
        "pollard_rho_exponent_log2": rho_log2_256,
        "model_vs_rho_worse_bits": round(model_vs_rho_bits, 6),
        "no_practical_attack_claim": True,
        "no_sub_sqrt_claim": True,
    }

    # Human-readable report on stdout (before the final machine JSON line).
    print("T-10395 toy conic-Veronese ECDLP-to-Problem-L reproduction")
    print("Parameters: n'=2, k=6, l=6, s=5 P-rows, t=7 Q-rows, C(12,6)=924.")
    for c in (c1, c2):
        print("\nCurve %s: y^2 = x^3 + %d x + %d over F_%d" % (c["label"], c["a"], c["b"], c["p"]))
        print("  exact order r=%d (prime=%s, non-anomalous=%s), disc=%d" % (
            c["r"], c["r_is_prime"], c["non_anomalous_r_neq_p"], c["discriminant"]))
        print("  P=%s Q=%s hidden_w=%d" % (c["P"], c["Q"], c["w_true"]))
        print("  unreduced [r]P=O: %s, [r]Q=O: %s" % (c["unreduced_rP_is_O"], c["unreduced_rQ_is_O"]))
        print("  passes used: %d; per-pass subset checks: %d (mixed=%d, pure_Q=%d)" % (
            c["passes_used"], c["subset_checks_per_pass"],
            c["mixed_subsets_per_pass"], c["pure_Q_subsets_per_pass"]))
        for lg in c["pass_logs"]:
            print("    pass %d: same_coll=%d opposite_coll=%d clean=%s rank(M)=%d "
                  "left_kernel_dim=%d singular_total=%d singular_mixed=%d valid_candidates=%d" % (
                      lg["pass"], lg["same_collisions"], lg["opposite_collisions"],
                      lg["clean_pass"], lg["rank12"], lg["left_kernel_dim"],
                      lg["singular_total"], lg["singular_mixed"], lg["valid_candidates"]))
        print("  total subset checks=%d (%.3f x r); naive expected checks~%.3f r; heuristic pass success=%.6f" % (
            c["actual_total_subset_checks"], c["actual_checks_over_r"],
            c["naive_expected_checks_over_r"], c["heuristic_pass_success_prob"]))
        print("  selected support=%s (forms=%s), A=%d, B=%d" % (
            c["selected_support"], c["selected_forms"], c["selected_A"], c["selected_B"]))
        print("  selected six points sum to O: %s; minor singular: %s; rank=%d" % (
            c["selected_six_points_sum_O"], True, c["selected_rank"]))
        print("  left-kernel zero-pattern vector zeros=%d, M^T v=0: %s" % (
            c["left_kernel_vector_zeros"], c["left_kernel_matrix_vector_zero"]))
        print("  recovered w=%d (matches hidden: %s, [w]P==Q)" % (
            c["w_recovered"], c["recovered_equals_hidden_w"]))
        print("  collision passes skipped=%d; same=%d opposite=%d; direct log checks=%d all_match=%s" % (
            c["collision_passes_skipped"], c["collision_same_total"],
            c["collision_opposite_total"], c["collision_direct_checks"],
            c["collision_direct_checks"] == c["collision_direct_matches"]))
    print("\nWhole-pass heuristic model (paper's 0.6*(ln n)^2/n arithmetic only):")
    print("  n=2^256: probabilities=%.12e, expected_passes=%.12e, log2=%.6f (~2^241.8)" % (
        model_prob_256, model_expected_passes_256, model_log2_expected_passes_256))
    print("  Pollard rho exponent 2^128; model is worse by %.3f bits; NO practical or sub-sqrt attack claim." % (
        model_vs_rho_bits))
    print("TOTAL VIOLATIONS: %d" % violations)
    print("ECDLP_RESULT_JSON: " + json.dumps(flat, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
