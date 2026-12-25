#!/usr/bin/env python3
"""T-9432: Pollard kangaroo step-mean optimality test on prime-order E/F_p.

Tests van Oorschot-Wiener law E[ops(m)] = W/(2m) + 2m + 2/theta
with m* = sqrt(W)/2 on certified 32-bit prime-order curves.

Pure stdlib, deterministic, <30s, flat ECDLP_RESULT_JSON output.
"""
import json
import random
import sys

W = 2 ** 20            # 1048576
SQRT_W = 1024          # sqrt(W)
M_STAR = SQRT_W // 2   # 512
STEP_MEANS = [M_STAR // 2, M_STAR, 2 * M_STAR]  # [256, 512, 1024]
THETA = 1 / 16         # DP density: x % 16 == 0
DP_MASK = 15
NUM_TARGETS_PER_CURVE = 40
MAX_STEPS = 300000

# Hardcoded certified 32-bit prime-order curves: (p, a, b, r, Px, Py)
# Each verified: r is prime, [r]P = O, r > 4*sqrt(p) (Hasse-unique)
CURVES = [
    (2147483993, 999817226, 610997297, 2147559329, 1684126070, 1642741870),
    (2147484223, 145640781, 241333715, 2147539421, 1091959324, 464125275),
    (2147484239, 238613744, 725657098, 2147503009, 1090531933, 520928310),
    (2147484259, 218368981, 1873596357, 2147563511, 690423966, 1250256402),
]


def inv_mod(a, p):
    return pow(a, p - 2, p)


def ec_add(P, Q, a, p):
    """Elliptic curve point addition in affine coordinates over F_p.
    None represents the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    """Scalar multiplication [k]P via double-and-add (unreduced)."""
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def is_distinguished(P):
    if P is None:
        return False
    return (P[0] & DP_MASK) == 0


def make_jump_table(m):
    """16-branch geometric jump table with mean jump size ~m."""
    table = []
    for i in range(16):
        jump = max(1, round(m * (2 ** i) / 4096))
        table.append(jump)
    return table


def kangaroo_solve(Q, P, a, p, r, jump_table, tame_start_dist, max_steps):
    """DP Pollard kangaroo: find n in [0,W] with Q = [n]P.

    Tame starts at position tame_start_dist (= W/2), point [tame_start_dist]P.
    Wild starts at Q = [n]P, position n.
    Both jump forward using jump_table indexed by x % 16.
    Distinguished points (x % 16 == 0) are stored; collision yields n.

    Returns (n_rec, walk_ops, success) where walk_ops counts EC additions
    during the walk only (excludes setup and verification).
    """
    # Precompute [jump]P for all 16 table entries
    jump_P = [ec_mul(jump, P, a, p) for jump in jump_table]

    # Tame state
    tame_point = ec_mul(tame_start_dist, P, a, p)   # [W/2]P
    tame_dist = tame_start_dist                         # position W/2

    # Wild state
    wild_point = Q                                      # [n]P, position n
    wild_dist = 0                                       # distance traveled

    dps = {}                                            # point -> (dist, side)
    walk_ops = 0

    for _step in range(max_steps):
        # ---- Move tame ----
        j = tame_point[0] & DP_MASK
        tame_point = ec_add(tame_point, jump_P[j], a, p)
        tame_dist += jump_table[j]
        walk_ops += 1

        if tame_point is not None and is_distinguished(tame_point):
            key = tame_point
            if key in dps:
                other_dist, other_side = dps[key]
                if other_side == 'w':
                    # Tame at position tame_dist; wild was at n + other_dist
                    # Collision: tame_dist == n + other_dist  =>  n = tame_dist - other_dist
                    n_rec = (tame_dist - other_dist) % r
                    if 0 <= n_rec <= W:
                        return n_rec, walk_ops, True
            else:
                dps[key] = (tame_dist, 't')

        # ---- Move wild ----
        j = wild_point[0] & DP_MASK
        wild_point = ec_add(wild_point, jump_P[j], a, p)
        wild_dist += jump_table[j]
        walk_ops += 1

        if wild_point is not None and is_distinguished(wild_point):
            key = wild_point
            if key in dps:
                other_dist, other_side = dps[key]
                if other_side == 't':
                    # Wild at position n + wild_dist; tame was at other_dist
                    # Collision: n + wild_dist == other_dist  =>  n = other_dist - wild_dist
                    n_rec = (other_dist - wild_dist) % r
                    if 0 <= n_rec <= W:
                        return n_rec, walk_ops, True
            else:
                dps[key] = (wild_dist, 'w')

    return None, walk_ops, False


def main():
    random.seed(20240615)

    results = {
        "ok": True,
        "task": "T-9432",
        "W": W,
        "sqrtW": SQRT_W,
        "m_star": M_STAR,
        "step_means": STEP_MEANS,
        "theta": THETA,
        "num_targets_per_curve": NUM_TARGETS_PER_CURVE,
        "curves": [],
        "summary": {},
        "verdict": {}
    }

    all_curves_verified = True
    all_recoveries_valid = True
    total_targets = 0
    total_success = 0

    ops_by_m = {m: [] for m in STEP_MEANS}

    for curve_idx, (p, a, b, r, Px, Py) in enumerate(CURVES):
        P = (Px, Py)

        # (1) Certify curve: verify [r]P = O (unreduced)
        rP = ec_mul(r, P, a, p)
        curve_ok = rP is None
        if not curve_ok:
            all_curves_verified = False

        # Precompute [W/2]P once per curve
        half_W_P = ec_mul(W // 2, P, a, p)

        curve_result = {
            "index": curve_idx,
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "r_bits": r.bit_length(),
            "P": [Px, Py],
            "rP_is_O": curve_ok,
            "targets": []
        }

        # Generate deterministic targets
        targets = []
        for t in range(NUM_TARGETS_PER_CURVE):
            n = random.randrange(W + 1)
            Q = ec_mul(n, P, a, p)
            targets.append((n, Q))

        for n_true, Q in targets:
            target_result = {
                "n_true": n_true,
                "Q": [Q[0], Q[1]] if Q is not None else None,
                "step_means": {}
            }

            for m in STEP_MEANS:
                jump_table = make_jump_table(m)
                n_rec, walk_ops, success = kangaroo_solve(
                    Q, P, a, p, r, jump_table, W // 2, MAX_STEPS
                )

                # Independent verification: [n_rec]P == Q (unreduced)
                verified = False
                if success and n_rec is not None:
                    check = ec_mul(n_rec, P, a, p)
                    verified = (check == Q)

                target_result["step_means"][str(m)] = {
                    "ops": walk_ops,
                    "n_rec": n_rec,
                    "success": success,
                    "verified": verified,
                    "ops_per_sqrtW": walk_ops / SQRT_W
                }

                ops_by_m[m].append(walk_ops)
                total_targets += 1
                if success and verified:
                    total_success += 1
                else:
                    all_recoveries_valid = False

            curve_result["targets"].append(target_result)

        results["curves"].append(curve_result)

    # Summary statistics per step-mean
    for m in STEP_MEANS:
        ops_list = ops_by_m[m]
        mean_ops = sum(ops_list) / len(ops_list)
        mean_ops_per_sqrtW = mean_ops / SQRT_W

        # Van Oorschot-Wiener prediction
        vow_pred_ops = W / (2 * m) + 2 * m + 2 / THETA
        vow_pred_per_sqrtW = vow_pred_ops / SQRT_W

        results["summary"][str(m)] = {
            "mean_ops": round(mean_ops, 4),
            "mean_ops_per_sqrtW": round(mean_ops_per_sqrtW, 6),
            "vow_pred_ops": round(vow_pred_ops, 4),
            "vow_pred_per_sqrtW": round(vow_pred_per_sqrtW, 6),
            "ratio_observed_to_vow": round(mean_ops / vow_pred_ops, 6) if vow_pred_ops > 0 else 0,
            "num_samples": len(ops_list)
        }

    # Verdict computations
    s = results["summary"]
    m_star_ops_psw = s[str(M_STAR)]["mean_ops_per_sqrtW"]
    vow_optimal = 2.0 + 2 / (THETA * SQRT_W)

    m_half = STEP_MEANS[0]
    m_double = STEP_MEANS[2]
    m_half_ops_psw = s[str(m_half)]["mean_ops_per_sqrtW"]
    m_double_ops_psw = s[str(m_double)]["mean_ops_per_sqrtW"]

    optimal_within_12pct = abs(m_star_ops_psw - vow_optimal) / vow_optimal <= 0.12
    beats_understepped = (m_half_ops_psw - m_star_ops_psw) / m_star_ops_psw >= 0.12
    beats_overstepped = (m_double_ops_psw - m_star_ops_psw) / m_star_ops_psw >= 0.12

    hypothesis_supports = (
        optimal_within_12pct
        and beats_understepped
        and beats_overstepped
        and total_success == total_targets
        and all_curves_verified
        and all_recoveries_valid
    )

    results["verdict"] = {
        "optimal_within_12pct": optimal_within_12pct,
        "optimal_observed": round(m_star_ops_psw, 6),
        "optimal_vow_expected": round(vow_optimal, 6),
        "optimal_deviation_pct": round(abs(m_star_ops_psw - vow_optimal) / vow_optimal * 100, 4),
        "beats_understepped_m_star_over_2": beats_understepped,
        "beats_overstepped_2_m_star": beats_overstepped,
        "understepped_ops_psw": round(m_half_ops_psw, 6),
        "overstepped_ops_psw": round(m_double_ops_psw, 6),
        "m_star_ops_psw": round(m_star_ops_psw, 6),
        "speedup_over_understepped_pct": round((m_half_ops_psw - m_star_ops_psw) / m_star_ops_psw * 100, 4),
        "speedup_over_overstepped_pct": round((m_double_ops_psw - m_star_ops_psw) / m_star_ops_psw * 100, 4),
        "all_100_percent_recovery": total_success == total_targets,
        "all_curves_verified": all_curves_verified,
        "all_recoveries_valid": all_recoveries_valid,
        "supports": hypothesis_supports,
        "outcome": "supports" if hypothesis_supports else "refutes"
    }

    results["total_targets"] = total_targets
    results["total_success"] = total_success
    results["all_curves_verified"] = all_curves_verified

    # Flat, timing-free result JSON on the final stdout line
    result_json = {"ok": hypothesis_supports, "outcome": results["verdict"]["outcome"]}
    print(json.dumps(results))
    print("ECDLP_RESULT_JSON: " + json.dumps(result_json))


if __name__ == "__main__":
    main()
