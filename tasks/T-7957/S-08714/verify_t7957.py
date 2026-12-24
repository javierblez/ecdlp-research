#!/usr/bin/env python3
"""Pure-stdlib empirical Pollard-rho coordinate benchmark on 22-bit P-256-like curves (T-7957).

Compares 3 coordinate systems across 3 deterministic 22-bit a = -3 prime-order curves
(20 deterministic ECDLP instances Q = [k]G per curve = 60 instances per coordinate system,
180 total verified scalar recoveries):
  1. Jacobian mixed-addition (Z2 = 1, exact 8M + 3S per Teske 20-adding step) with
     distinguished-point normalization ONLY on DP hits (d = 2, mask 0x3).
  2. Standard projective addition (EFD add-1998-cmo-2, exact 12M + 2S per Teske 20-adding step)
     with distinguished-point normalization ONLY on DP hits (d = 2, mask 0x3).
  3. Batched-affine Montgomery simultaneous inversion (B = 32 parallel walks, exact
     (5 - 3/B)M + 1S + (1/B)I per step, canonical affine x-coordinate Teske 20-adding walk,
     DP mask d = 5).

Reports exact per-step M/S/I counts and mean step counts vs sqrt(pi * r / 2), highlighting both
the per-step arithmetic cost and the projective/Jacobian non-canonicality 2^d DP overhead.
Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json
import math

# ---------------------------------------------------------------------------
# Three inline certified 22-bit a = -3 prime-order curves (p == 3 mod 4)
# ---------------------------------------------------------------------------
CURVES = [
    {"name": "C22_1", "p": 2200031, "a": -3, "b": 26, "r": 2199823, "G": (1, 992301)},
    {"name": "C22_2", "p": 3100007, "a": -3, "b": 3, "r": 3097777, "G": (1, 1)},
    {"name": "C22_3", "p": 3900067, "a": -3, "b": 1, "r": 3899309, "G": (3, 2273692)},
]


def det_int(label, mod):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return (int.from_bytes(h, "big") % (mod - 2)) + 1


# ---------------------------------------------------------------------------
# Exact affine arithmetic (for setup, verification, and batched Montgomery rho)
# ---------------------------------------------------------------------------
def aff_on_curve(pt, p, a, b):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def aff_add(P1, P2, p, a):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if y1 != y2 or y1 == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def aff_mul(k, pt, p, a):
    if k == 0 or pt is None:
        return None
    acc = None
    base = pt
    while k > 0:
        if k & 1:
            acc = aff_add(acc, base, p, a)
        base = aff_add(base, base, p, a)
        k >>= 1
    return acc


# ---------------------------------------------------------------------------
# Single-step instrumented formulas to certify exact M/S/I per step
# ---------------------------------------------------------------------------
def jac_dbl_neg3_step(X, Y, Z, p):
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    delta = (Z * Z) % p
    gamma = (Y * Y) % p
    beta = (X * gamma) % p
    alpha = (3 * (X - delta) * (X + delta)) % p
    X3 = (alpha * alpha - 8 * beta) % p
    Z3 = ((Y + Z) * (Y + Z) - gamma - delta) % p
    Y3 = (alpha * (4 * beta - X3) - 8 * gamma * gamma) % p
    return (X3, Y3, Z3)


def jac_madd_step(X1, Y1, Z1, x2, y2, p):
    """Exact 8M + 3S mixed Jacobian-affine addition (Z2 = 1)."""
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % p               # S1
    U2 = (x2 * Z1Z1) % p               # M1
    S2 = (y2 * Z1 * Z1Z1) % p          # M2, M3
    H = (U2 - X1) % p
    r = (S2 - Y1) % p
    if H == 0:
        return jac_dbl_neg3_step(X1, Y1, Z1, p) if r == 0 else (1, 1, 0)
    HH = (H * H) % p                   # S2
    HHH = (H * HH) % p                 # M4
    V = (X1 * HH) % p                  # M5
    X3 = (r * r - HHH - 2 * V) % p     # S3
    Y3 = (r * (V - X3) - Y1 * HHH) % p # M6, M7
    Z3 = (Z1 * H) % p                  # M8
    return (X3, Y3, Z3)


def proj_dbl_step(X, Y, Z, p, a):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    w = (a * Z * Z + 3 * X * X) % p
    s = (Y * Z) % p
    B = (X * Y * s) % p
    h = (w * w - 8 * B) % p
    X3 = (2 * h * s) % p
    Y3 = (w * (4 * B - h) - 8 * Y * Y * s * s) % p
    Z3 = (8 * s * s * s) % p
    return (X3, Y3, Z3)


def proj_add_12m2s_step(X1, Y1, Z1, X2, Y2, Z2, p, a):
    """Exact 12M + 2S general projective addition (EFD add-1998-cmo-2)."""
    if Z1 == 0:
        return (X2, Y2, Z2)
    if Z2 == 0:
        return (X1, Y1, Z1)
    Y1Z2 = (Y1 * Z2) % p               # M1
    X1Z2 = (X1 * Z2) % p               # M2
    Z1Z2 = (Z1 * Z2) % p               # M3
    u = (Y2 * Z1 - Y1Z2) % p           # M4
    v = (X2 * Z1 - X1Z2) % p           # M5
    if v == 0:
        return proj_dbl_step(X1, Y1, Z1, p, a) if u == 0 else (0, 1, 0)
    uu = (u * u) % p                   # S1
    vv = (v * v) % p                   # S2
    vvv = (v * vv) % p                 # M6
    Rc = (vv * X1Z2) % p               # M7
    Ac = (uu * Z1Z2 - vvv - 2 * Rc) % p  # M8
    X3 = (v * Ac) % p                  # M9
    Y3 = (u * (Rc - Ac) - vvv * Y1Z2) % p  # M10, M11
    Z3 = (vvv * Z1Z2) % p              # M12
    return (X3, Y3, Z3)


def montgomery_batch_inv(vals, p):
    """Simultaneous inversion of n nonzero elements mod p: exact 3(n-1)M + 1I."""
    n = len(vals)
    if n == 0:
        return []
    pref = [0] * n
    pref[0] = vals[0]
    for i in range(1, n):
        pref[i] = (pref[i - 1] * vals[i]) % p
    inv_all = pow(pref[-1], -1, p)
    res = [0] * n
    for i in range(n - 1, 0, -1):
        res[i] = (inv_all * pref[i - 1]) % p
        inv_all = (inv_all * vals[i]) % p
    res[0] = inv_all
    return res


# ---------------------------------------------------------------------------
# Teske 20-adding table construction
# ---------------------------------------------------------------------------
def build_teske_table(curve, inst_tag, G, Q):
    p, a, r = curve["p"], curve["a"] % curve["p"], curve["r"]
    table = []
    for j in range(20):
        aj = det_int(f"{inst_tag}:T:{j}:a", r)
        bj = det_int(f"{inst_tag}:T:{j}:b", r)
        Pj = aff_add(aff_mul(aj, G, p, a), aff_mul(bj, Q, p, a), p, a)
        # Non-trivial projective Z for general 12M+2S projective table entries
        zj = det_int(f"{inst_tag}:T:{j}:z", p)
        Pj_proj = ((Pj[0] * zj) % p, (Pj[1] * zj) % p, zj)
        table.append((aj, bj, Pj, Pj_proj))
    return table


# ---------------------------------------------------------------------------
# Solver 1: Jacobian mixed-add (8M+3S) Teske 20-adding Pollard-rho (DP-only norm)
# ---------------------------------------------------------------------------
def solve_jac_mixed_rho(curve, G, Q, inst_tag, dp_bits=2):
    p, r = curve["p"], curve["r"]
    a_mod = curve["a"] % p
    table = build_teske_table(curve, inst_tag, G, Q)
    dp_mask = (1 << dp_bits) - 1
    dp_table = {}  # affine (x, y) -> (alpha, beta)

    steps = 0
    dp_hits = 0
    muls = 0
    sqrs = 0
    invs = 0
    restart = 0

    while True:
        ca = det_int(f"{inst_tag}:jac:start:{restart}:a", r)
        cb = det_int(f"{inst_tag}:jac:start:{restart}:b", r)
        P0 = aff_add(aff_mul(ca, G, p, a_mod), aff_mul(cb, Q, p, a_mod), p, a_mod)
        X, Y, Z = P0[0], P0[1], 1
        restart += 1

        for _ in range(40000):
            # Teske 20-adding step using Jacobian mixed-add (8M + 3S, Z2 = 1)
            idx = X % 20
            aj, bj, (x2, y2), _ = table[idx]
            X, Y, Z = jac_madd_step(X, Y, Z, x2, y2, p)
            ca = (ca + aj) % r
            cb = (cb + bj) % r
            steps += 1
            muls += 8
            sqrs += 3

            if Z == 0:
                break

            # Normalize ONLY on DP hits: (X & dp_mask) == 0 -> 1I + 3M + 1S
            if (X & dp_mask) == 0:
                dp_hits += 1
                zinv = pow(Z, -1, p)
                z2 = (zinv * zinv) % p
                z3 = (z2 * zinv) % p
                ax = (X * z2) % p
                ay = (Y * z3) % p
                invs += 1
                muls += 3
                sqrs += 1
                key = (ax, ay)
                if key in dp_table:
                    pa, pb = dp_table[key]
                    if pb != cb:
                        k = ((ca - pa) * pow((pb - cb) % r, -1, r)) % r
                        return k, steps, dp_hits, muls, sqrs, invs
                    else:
                        break
                dp_table[key] = (ca, cb)


# ---------------------------------------------------------------------------
# Solver 2: Standard projective (12M+2S) Teske 20-adding Pollard-rho (DP-only norm)
# ---------------------------------------------------------------------------
def solve_proj_12m2s_rho(curve, G, Q, inst_tag, dp_bits=2):
    p, r = curve["p"], curve["r"]
    a_mod = curve["a"] % p
    table = build_teske_table(curve, inst_tag, G, Q)
    dp_mask = (1 << dp_bits) - 1
    dp_table = {}

    steps = 0
    dp_hits = 0
    muls = 0
    sqrs = 0
    invs = 0
    restart = 0

    while True:
        ca = det_int(f"{inst_tag}:proj:start:{restart}:a", r)
        cb = det_int(f"{inst_tag}:proj:start:{restart}:b", r)
        P0 = aff_add(aff_mul(ca, G, p, a_mod), aff_mul(cb, Q, p, a_mod), p, a_mod)
        X, Y, Z = P0[0], P0[1], 1
        restart += 1

        for _ in range(40000):
            idx = X % 20
            aj, bj, _, (X2, Y2, Z2) = table[idx]
            X, Y, Z = proj_add_12m2s_step(X, Y, Z, X2, Y2, Z2, p, a_mod)
            ca = (ca + aj) % r
            cb = (cb + bj) % r
            steps += 1
            muls += 12
            sqrs += 2

            if Z == 0:
                break

            # Normalize ONLY on DP hits: (X & dp_mask) == 0 -> 1I + 2M
            if (X & dp_mask) == 0:
                dp_hits += 1
                zinv = pow(Z, -1, p)
                ax = (X * zinv) % p
                ay = (Y * zinv) % p
                invs += 1
                muls += 2
                key = (ax, ay)
                if key in dp_table:
                    pa, pb = dp_table[key]
                    if pb != cb:
                        k = ((ca - pa) * pow((pb - cb) % r, -1, r)) % r
                        return k, steps, dp_hits, muls, sqrs, invs
                    else:
                        break
                dp_table[key] = (ca, cb)


# ---------------------------------------------------------------------------
# Solver 3: Batched-affine Montgomery inversion (B = 32 parallel walks, canonical x)
# ---------------------------------------------------------------------------
def solve_batched_affine_rho(curve, G, Q, inst_tag, batch_size=32, dp_bits=5):
    p, r = curve["p"], curve["r"]
    a_mod = curve["a"] % p
    table = build_teske_table(curve, inst_tag, G, Q)
    dp_mask = (1 << dp_bits) - 1
    dp_table = {}

    walks = []
    for w in range(batch_size):
        ca = det_int(f"{inst_tag}:baff:w:{w}:a", r)
        cb = det_int(f"{inst_tag}:baff:w:{w}:b", r)
        P0 = aff_add(aff_mul(ca, G, p, a_mod), aff_mul(cb, Q, p, a_mod), p, a_mod)
        walks.append([P0[0], P0[1], ca, cb])

    steps = 0
    dp_hits = 0
    muls = 0
    sqrs = 0
    invs = 0
    restart_ctr = batch_size

    while True:
        # Prepare batch of B canonical affine additions via Montgomery simultaneous inversion
        idxs = [w[0] % 20 for w in walks]
        dxs = []
        valid_pos = []
        for i, w in enumerate(walks):
            x1, y1, ca, cb = w
            aj, bj, (x2, y2), _ = table[idxs[i]]
            dx = (x2 - x1) % p
            if dx == 0:
                # Rare doubling or infinity edge case: handle individually
                P_new = aff_add((x1, y1), (x2, y2), p, a_mod)
                if P_new is None:
                    ca2 = det_int(f"{inst_tag}:baff:r:{restart_ctr}:a", r)
                    cb2 = det_int(f"{inst_tag}:baff:r:{restart_ctr}:b", r)
                    restart_ctr += 1
                    P_new = aff_add(aff_mul(ca2, G, p, a_mod), aff_mul(cb2, Q, p, a_mod), p, a_mod)
                    walks[i] = [P_new[0], P_new[1], ca2, cb2]
                else:
                    walks[i] = [P_new[0], P_new[1], (ca + aj) % r, (cb + bj) % r]
                steps += 1
                muls += 2
                sqrs += 2
                invs += 1
            else:
                dxs.append(dx)
                valid_pos.append(i)

        n_b = len(valid_pos)
        if n_b > 0:
            inv_dxs = montgomery_batch_inv(dxs, p)
            # Montgomery simultaneous inversion exact cost: 3*(n_b - 1) M + 1 I
            muls += 3 * (n_b - 1)
            invs += 1
            for k_idx, pos in enumerate(valid_pos):
                x1, y1, ca, cb = walks[pos]
                aj, bj, (x2, y2), _ = table[idxs[pos]]
                lam = ((y2 - y1) * inv_dxs[k_idx]) % p  # M1
                x3 = (lam * lam - x1 - x2) % p          # S1
                y3 = (lam * (x1 - x3) - y1) % p         # M2
                ca_new = (ca + aj) % r
                cb_new = (cb + bj) % r
                walks[pos] = [x3, y3, ca_new, cb_new]
                steps += 1
                muls += 2
                sqrs += 1

                if (x3 & dp_mask) == 0:
                    dp_hits += 1
                    key = (x3, y3)
                    if key in dp_table:
                        pa, pb = dp_table[key]
                        if pb != cb_new:
                            k_sol = ((ca_new - pa) * pow((pb - cb_new) % r, -1, r)) % r
                            return k_sol, steps, dp_hits, muls, sqrs, invs
                        # Same-trail collision: respawn this walk
                        ca2 = det_int(f"{inst_tag}:baff:r:{restart_ctr}:a", r)
                        cb2 = det_int(f"{inst_tag}:baff:r:{restart_ctr}:b", r)
                        restart_ctr += 1
                        P_new = aff_add(
                            aff_mul(ca2, G, p, a_mod), aff_mul(cb2, Q, p, a_mod), p, a_mod
                        )
                        walks[pos] = [P_new[0], P_new[1], ca2, cb2]
                    else:
                        dp_table[key] = (ca_new, cb_new)


def main():
    violations = 0
    INSTANCES_PER_CURVE = 20

    # Verify Montgomery simultaneous inversion exactness on a 32-element test vector
    p0 = CURVES[0]["p"]
    test_vals = [det_int(f"T-7957:mont:{i}", p0) for i in range(32)]
    test_invs = montgomery_batch_inv(test_vals, p0)
    for v, iv in zip(test_vals, test_invs):
        if (v * iv) % p0 != 1:
            violations += 1

    # Verify all 3 curves inline: G on curve, [r]G = O, [r-1]G = -G
    for c in CURVES:
        p, a_mod, b, r, G = c["p"], c["a"] % c["p"], c["b"], c["r"], c["G"]
        if not aff_on_curve(G, p, a_mod, b):
            violations += 1
        if aff_mul(r, G, p, a_mod) is not None:
            violations += 1
        rm1G = aff_mul(r - 1, G, p, a_mod)
        if rm1G != (G[0], (-G[1]) % p):
            violations += 1

    # Totals across all 60 instances for each coordinate system
    stats = {
        "jac": {"solved": 0, "steps": 0, "dp_hits": 0, "muls": 0, "sqrs": 0, "invs": 0, "ratio_sum": 0.0},
        "proj": {"solved": 0, "steps": 0, "dp_hits": 0, "muls": 0, "sqrs": 0, "invs": 0, "ratio_sum": 0.0},
        "baff": {"solved": 0, "steps": 0, "dp_hits": 0, "muls": 0, "sqrs": 0, "invs": 0, "ratio_sum": 0.0},
    }

    for c_idx, c in enumerate(CURVES):
        p, a_mod, r, G = c["p"], c["a"] % c["p"], c["r"], c["G"]
        expected_rho = math.sqrt(math.pi * r / 2.0)

        for i in range(INSTANCES_PER_CURVE):
            inst_tag = f"T-7957:{c['name']}:inst:{i}"
            k_true = det_int(f"{inst_tag}:secret_k", r)
            Q = aff_mul(k_true, G, p, a_mod)

            # 1. Jacobian mixed-add (8M + 3S, DP-only norm d=2)
            k_j, st_j, dp_j, m_j, s_j, inv_j = solve_jac_mixed_rho(c, G, Q, inst_tag, dp_bits=2)
            if k_j == k_true and aff_mul(k_j, G, p, a_mod) == Q:
                stats["jac"]["solved"] += 1
            else:
                violations += 1
            stats["jac"]["steps"] += st_j
            stats["jac"]["dp_hits"] += dp_j
            stats["jac"]["muls"] += m_j
            stats["jac"]["sqrs"] += s_j
            stats["jac"]["invs"] += inv_j
            stats["jac"]["ratio_sum"] += st_j / expected_rho

            # 2. Standard projective (12M + 2S, DP-only norm d=2)
            k_p, st_p, dp_p, m_p, s_p, inv_p = solve_proj_12m2s_rho(c, G, Q, inst_tag, dp_bits=2)
            if k_p == k_true and aff_mul(k_p, G, p, a_mod) == Q:
                stats["proj"]["solved"] += 1
            else:
                violations += 1
            stats["proj"]["steps"] += st_p
            stats["proj"]["dp_hits"] += dp_p
            stats["proj"]["muls"] += m_p
            stats["proj"]["sqrs"] += s_p
            stats["proj"]["invs"] += inv_p
            stats["proj"]["ratio_sum"] += st_p / expected_rho

            # 3. Batched-affine Montgomery inversion (B=32, canonical affine DP d=5)
            k_b, st_b, dp_b, m_b, s_b, inv_b = solve_batched_affine_rho(
                c, G, Q, inst_tag, batch_size=32, dp_bits=5
            )
            if k_b == k_true and aff_mul(k_b, G, p, a_mod) == Q:
                stats["baff"]["solved"] += 1
            else:
                violations += 1
            stats["baff"]["steps"] += st_b
            stats["baff"]["dp_hits"] += dp_b
            stats["baff"]["muls"] += m_b
            stats["baff"]["sqrs"] += s_b
            stats["baff"]["invs"] += inv_b
            stats["baff"]["ratio_sum"] += st_b / expected_rho

    total_inst = len(CURVES) * INSTANCES_PER_CURVE

    def per_step_x100(st_dict, key):
        return round(st_dict[key] * 100 / st_dict["steps"])

    # Standard cost model: S = 0.8M, I = 80M (scaled by 100 for exact integer JSON)
    def total_equiv_m(st_dict):
        return round(st_dict["muls"] + 0.8 * st_dict["sqrs"] + 80.0 * st_dict["invs"])

    out = {
        "task": "T-7957",
        "ok": violations == 0,
        "violations": violations,
        "curves_count": len(CURVES),
        "instances_per_curve": INSTANCES_PER_CURVE,
        "total_instances": total_inst,
        "jac_solved": stats["jac"]["solved"],
        "proj_solved": stats["proj"]["solved"],
        "baff_solved": stats["baff"]["solved"],
        "jac_step_base_muls": 8,
        "jac_step_base_sqrs": 3,
        "proj_step_base_muls": 12,
        "proj_step_base_sqrs": 2,
        "baff_batch_size": 32,
        "jac_mean_steps": round(stats["jac"]["steps"] / total_inst),
        "proj_mean_steps": round(stats["proj"]["steps"] / total_inst),
        "baff_mean_steps": round(stats["baff"]["steps"] / total_inst),
        "jac_mean_ratio_vs_sqrt_pir2_x100": round(stats["jac"]["ratio_sum"] * 100 / total_inst),
        "proj_mean_ratio_vs_sqrt_pir2_x100": round(stats["proj"]["ratio_sum"] * 100 / total_inst),
        "baff_mean_ratio_vs_sqrt_pir2_x100": round(stats["baff"]["ratio_sum"] * 100 / total_inst),
        "jac_muls_per_step_x100": per_step_x100(stats["jac"], "muls"),
        "jac_sqrs_per_step_x100": per_step_x100(stats["jac"], "sqrs"),
        "jac_invs_per_step_x100": per_step_x100(stats["jac"], "invs"),
        "proj_muls_per_step_x100": per_step_x100(stats["proj"], "muls"),
        "proj_sqrs_per_step_x100": per_step_x100(stats["proj"], "sqrs"),
        "proj_invs_per_step_x100": per_step_x100(stats["proj"], "invs"),
        "baff_muls_per_step_x100": per_step_x100(stats["baff"], "muls"),
        "baff_sqrs_per_step_x100": per_step_x100(stats["baff"], "sqrs"),
        "baff_invs_per_step_x100": per_step_x100(stats["baff"], "invs"),
        "jac_total_equiv_m": total_equiv_m(stats["jac"]),
        "proj_total_equiv_m": total_equiv_m(stats["proj"]),
        "baff_total_equiv_m": total_equiv_m(stats["baff"]),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        "T-7957 22-bit P-256-like Pollard-rho coordinate benchmark: "
        f"solved jac={stats['jac']['solved']}/60, proj={stats['proj']['solved']}/60, "
        f"baff={stats['baff']['solved']}/60."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
