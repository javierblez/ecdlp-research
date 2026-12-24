#!/usr/bin/env python3
"""T-7694: Synthetic-curve calibration of Cheon d=2 (+- two-branch MITM) vs BSGS
across prime-order subgroups with r from ~2^20 to ~2^40 over 44-53 bit prime fields.

Pure stdlib Python, fixed deterministic seeds, Montgomery-batched affine EC arithmetic.
Every recovered scalar alpha is verified by [alpha]P = Q and [alpha^2]P = R.
Honest accounting reports BOTH table-entry steps (Cheon/BSGS ratio near sqrt(1/2))
AND exact EC point additions (including both additions per 2nd-difference step).
Auxiliary-input scope only; no o(sqrt(r)) claim for standard ECDLP instances.
"""

import hashlib
import json
import math
import time


# Six certified synthetic curves over 45-53 bit prime fields with prime subgroup
# orders r spanning 2^20, 2^24, 2^28, 2^32, 2^36, 2^40.
# Mix of a=0 (p = 6*k*r - 1, p == 2 mod 3 => #E = p+1) and a!=0 (p = 4*k*r - 1,
# p == 3 mod 4, y^2 = x^3 + a*x => #E = p+1) curves.
CURVE_SPECS = [
    {"rbits": 20, "pbits": 45, "a": 0, "b": 3, "trials": 20},
    {"rbits": 24, "pbits": 45, "a": 7, "b": 0, "trials": 20},
    {"rbits": 28, "pbits": 49, "a": 0, "b": 3, "trials": 16},
    {"rbits": 32, "pbits": 49, "a": 5, "b": 0, "trials": 12},
    {"rbits": 36, "pbits": 52, "a": 0, "b": 3, "trials": 6},
    {"rbits": 40, "pbits": 53, "a": 0, "b": 3, "trials": 3},
]


def is_prime_u64(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p, a):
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


def ec_mul_counted(k, P, p, a):
    """Double-and-add returning (point, ec_ops)."""
    if k < 0:
        return ec_mul_counted(-k, ec_neg(P, p), p, a)
    R = None
    B = P
    ops = 0
    while k > 0:
        if k & 1:
            if R is not None and B is not None:
                ops += 1
            R = ec_add(R, B, p, a)
        k >>= 1
        if k:
            if B is not None:
                ops += 1
            B = ec_add(B, B, p, a)
    return R, ops


def ec_mul(k, P, p, a):
    return ec_mul_counted(k, P, p, a)[0]


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def batch_add_const(pts, Q, p, a):
    """In-place pts[i] += Q using Montgomery's batch inversion (1 inverse per batch)."""
    if Q is None:
        return
    qx, qy = Q
    n = len(pts)
    diffs = [1] * n
    prods = [1] * n
    acc = 1
    for i in range(n):
        P = pts[i]
        if P is not None and P[0] != qx:
            d = (qx - P[0]) % p
            diffs[i] = d
            acc = (acc * d) % p
        prods[i] = acc
    inv_acc = pow(acc, -1, p)
    for i in range(n - 1, -1, -1):
        P = pts[i]
        if P is None or P[0] == qx:
            pts[i] = ec_add(P, Q, p, a)
            continue
        prev = prods[i - 1] if i > 0 else 1
        inv_d = (inv_acc * prev) % p
        inv_acc = (inv_acc * diffs[i]) % p
        px, py = P
        lam = ((qy - py) * inv_d) % p
        x3 = (lam * lam - px - qx) % p
        pts[i] = (x3, (lam * (px - x3) - py) % p)


def batch_add_pairs(pts, deltas, p, a):
    """In-place pts[i] += deltas[i] using Montgomery's batch inversion."""
    n = len(pts)
    diffs = [1] * n
    prods = [1] * n
    acc = 1
    for i in range(n):
        P = pts[i]
        Q = deltas[i]
        if P is not None and Q is not None and P[0] != Q[0]:
            d = (Q[0] - P[0]) % p
            diffs[i] = d
            acc = (acc * d) % p
        prods[i] = acc
    inv_acc = pow(acc, -1, p)
    for i in range(n - 1, -1, -1):
        P = pts[i]
        Q = deltas[i]
        if P is None or Q is None or P[0] == Q[0]:
            pts[i] = ec_add(P, Q, p, a)
            continue
        prev = prods[i - 1] if i > 0 else 1
        inv_d = (inv_acc * prev) % p
        inv_acc = (inv_acc * diffs[i]) % p
        px, py = P
        qx, qy = Q
        lam = ((qy - py) * inv_d) % p
        x3 = (lam * lam - px - qx) % p
        pts[i] = (x3, (lam * (px - x3) - py) % p)


def build_curve(spec):
    rbits, pbits, a, b = spec["rbits"], spec["pbits"], spec["a"], spec["b"]
    r = (1 << rbits) + 1
    while not is_prime_u64(r):
        r += 2
    if a == 0:
        # p = 6*k*r - 1 => p == 2 mod 3 => #E(y^2 = x^3 + b) = p + 1 = 6*k*r
        k = max(1, (1 << (pbits - rbits)) // 6)
        while True:
            p = 6 * k * r - 1
            if p.bit_length() >= pbits and p % 3 == 2 and is_prime_u64(p):
                cof = 6 * k
                break
            k += 1
        base = (1, 2)  # 2^2 = 1^3 + 3
        assert on_curve(base, p, a, b)
    else:
        # p = 4*k*r - 1 => p == 3 mod 4 => #E(y^2 = x^3 + a*x) = p + 1 = 4*k*r
        k = max(1, (1 << (pbits - rbits)) // 4)
        while True:
            p = 4 * k * r - 1
            if p.bit_length() >= pbits and p % 4 == 3 and is_prime_u64(p):
                cof = 4 * k
                break
            k += 1
        base = None
        for x in range(1, 200):
            rhs = (x * x * x + a * x) % p
            y = pow(rhs, (p + 1) // 4, p)
            if (y * y) % p == rhs and y != 0:
                cand = ec_mul(cof, (x, y), p, a)
                if cand is not None:
                    base = (x, y)
                    break
        assert base is not None
    G = ec_mul(cof, base, p, a)
    disc_ok = (4 * pow(a, 3, p) + 27 * b * b) % p != 0
    assert is_prime_u64(p) and is_prime_u64(r) and disc_ok
    assert G is not None and on_curve(G, p, a, b) and ec_mul(r, G, p, a) is None
    return {
        "rbits": rbits,
        "pbits": p.bit_length(),
        "p": p,
        "r": r,
        "a": a,
        "b": b,
        "G": G,
        "trials": spec["trials"],
    }


def det_alpha(rbits, trial, r):
    digest = hashlib.sha256(f"T7694-r{rbits}-t{trial}".encode()).digest()
    return 1 + (int.from_bytes(digest, "big") % (r - 1))


def solve_bsgs(P, Q, p, a, r):
    """Standard BSGS with M = isqrt(r) + 1 using W-lane Montgomery batching."""
    M = math.isqrt(r) + 1
    W = min(256, max(1, M // 16))
    adds = 0

    # Baby table: [j]P for 0 <= j < M
    baby = {}
    lanes = [None] * W
    cur = None
    for s in range(W):
        lanes[s] = cur
        if cur is not None:
            adds += 1
        cur = ec_add(cur, P, p, a)
    step_W = cur  # [W]P

    j_base = 0
    while j_base < M:
        lim = min(W, M - j_base)
        for s in range(lim):
            pt = lanes[s]
            if pt not in baby:
                baby[pt] = j_base + s
        j_base += W
        if j_base < M:
            batch_add_const(lanes, step_W, p, a)
            adds += min(W, M - j_base)

    baby_steps = M

    # Giant scan: Q - [i*M]P for i = 0, 1, ...
    step_M, ops_m = ec_mul_counted(M, P, p, a)
    adds += ops_m
    neg_step_M = ec_neg(step_M, p)
    step_WM, ops_wm = ec_mul_counted(W, neg_step_M, p, a)
    adds += ops_wm

    glanes = [None] * W
    gcur = Q
    for s in range(W):
        glanes[s] = gcur
        if s + 1 < W:
            gcur = ec_add(gcur, neg_step_M, p, a)
            adds += 1

    i_base = 0
    giant_steps = 0
    max_i = (r // M) + 2
    while i_base <= max_i:
        for s in range(W):
            i = i_base + s
            if i > max_i:
                break
            giant_steps = i + 1
            pt = glanes[s]
            if pt in baby:
                alpha = (baby[pt] + i * M) % r
                return alpha, baby_steps, giant_steps, adds
        i_base += W
        batch_add_const(glanes, step_WM, p, a)
        adds += W

    raise RuntimeError("BSGS failed to find discrete log")


def solve_cheon_d2(P, Q, R, p, a, r):
    """Cheon/Brown-Gallant d=2 two-branch (+-) MITM:
    Baby:  B_j = R - [2j]Q + [j^2]P = [(alpha - j)^2]P,  0 <= j < u
    Giant: C_i = [(i*u)^2]P,                              0 <= i <= u
    with u = isqrt(r // 2) + 1 (so 2*u^2 > r).
    Uses W-lane O(1) 2nd-difference recurrence with Montgomery batching.
    Counts both table entries (steps) and exact EC additions + spurious candidates.
    """
    u = math.isqrt(r // 2) + 1
    W = min(256, max(1, u // 16))
    adds = 0

    # --- Baby table setup: 0 <= j < u ---
    twoP = ec_add(P, P, p, a)
    twoQ = ec_add(Q, Q, p, a)
    adds += 2

    # Serial first W lanes: B_0 = R, Delta_0 = P - 2Q, B_{s+1} = B_s + Delta_s, Delta_{s+1} = Delta_s + 2P
    B_lanes = [None] * W
    B_cur = R
    Delta_cur = ec_add(P, ec_neg(twoQ, p), p, a)
    adds += 1
    for s in range(W):
        B_lanes[s] = B_cur
        if s + 1 < W:
            B_cur = ec_add(B_cur, Delta_cur, p, a)
            Delta_cur = ec_add(Delta_cur, twoP, p, a)
            adds += 2

    # Lane step D_s = [W^2 + 2*W*s]P - [2*W]Q, advancing by [2*W^2]P per round
    W2P, op1 = ec_mul_counted(W * W, P, p, a)
    twoWQ, op2 = ec_mul_counted(2 * W, Q, p, a)
    twoWP, op3 = ec_mul_counted(2 * W, P, p, a)
    twoW2P = ec_add(W2P, W2P, p, a)
    adds += op1 + op2 + op3 + 1

    D_lanes = [None] * W
    D_cur = ec_add(W2P, ec_neg(twoWQ, p), p, a)
    adds += 1
    for s in range(W):
        D_lanes[s] = D_cur
        if s + 1 < W:
            D_cur = ec_add(D_cur, twoWP, p, a)
            adds += 1

    baby = {}
    baby_dup = {}  # handles rare case where two baby indices collide (j1 + j2 = 2*alpha mod r)
    baby_collisions = 0
    j_base = 0
    while j_base < u:
        lim = min(W, u - j_base)
        for s in range(lim):
            pt = B_lanes[s]
            j = j_base + s
            if pt not in baby:
                baby[pt] = j
            else:
                baby_collisions += 1
                if pt not in baby_dup:
                    baby_dup[pt] = [baby[pt], j]
                else:
                    baby_dup[pt].append(j)
        j_base += W
        if j_base < u:
            batch_add_pairs(B_lanes, D_lanes, p, a)
            batch_add_const(D_lanes, twoW2P, p, a)
            adds += 2 * min(W, u - j_base)

    baby_steps = u

    # --- Giant scan: C_i = [(i*u)^2]P for i = 0, 1, ..., u ---
    u2_mod = (u * u) % r
    u2P, op4 = ec_mul_counted(u2_mod, P, p, a)
    two_u2P = ec_add(u2P, u2P, p, a)
    adds += op4 + 1

    C_lanes = [None] * W
    C_cur = None  # C_0 = O
    G_cur = u2P   # C_1 - C_0 = u^2 P
    for s in range(W):
        C_lanes[s] = C_cur
        if s + 1 < W:
            C_cur = ec_add(C_cur, G_cur, p, a)
            G_cur = ec_add(G_cur, two_u2P, p, a)
            adds += 2

    # Lane step Gamma_s = [(W^2 + 2*W*s) * u^2]P, advancing by [2*W^2*u^2]P per round
    W2u2P, op5 = ec_mul_counted((W * W * u2_mod) % r, P, p, a)
    twoWu2P, op6 = ec_mul_counted((2 * W * u2_mod) % r, P, p, a)
    twoW2u2P = ec_add(W2u2P, W2u2P, p, a)
    adds += op5 + op6 + 1

    Gam_lanes = [None] * W
    Gam_cur = W2u2P
    for s in range(W):
        Gam_lanes[s] = Gam_cur
        if s + 1 < W:
            Gam_cur = ec_add(Gam_cur, twoWu2P, p, a)
            adds += 1

    i_base = 0
    giant_steps = 0
    table_hits = 0
    spurious_candidates = 0
    spurious_table_hits = 0
    while i_base <= u:
        for s in range(W):
            i = i_base + s
            if i > u:
                break
            giant_steps = i + 1
            pt = C_lanes[s]
            if pt in baby:
                table_hits += 1
                j_list = baby_dup[pt] if pt in baby_dup else [baby[pt]]
                hit_solved = False
                for j in j_list:
                    cands = [(j + i * u) % r]
                    if i > 0:
                        cands.append((j - i * u) % r)
                    for cand in cands:
                        candP, op_v = ec_mul_counted(cand, P, p, a)
                        adds += op_v
                        if candP == Q:
                            return (
                                cand,
                                baby_steps,
                                giant_steps,
                                adds,
                                table_hits,
                                spurious_candidates,
                                spurious_table_hits,
                                baby_collisions,
                            )
                        spurious_candidates += 1
                if not hit_solved:
                    spurious_table_hits += 1
        i_base += W
        if i_base <= u:
            batch_add_pairs(C_lanes, Gam_lanes, p, a)
            batch_add_const(Gam_lanes, twoW2u2P, p, a)
            adds += 2 * min(W, u - i_base + 1)

    raise RuntimeError("Cheon d=2 failed to recover alpha")


def ols_slope(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main():
    t0 = time.perf_counter()
    violations = 0
    curves = [build_curve(spec) for spec in CURVE_SPECS]

    total_instances = 0
    verified_Q = 0
    verified_R = 0
    verified_bsgs_match = 0
    total_table_hits = 0
    total_spurious_candidates = 0
    total_spurious_table_hits = 0
    total_baby_collisions = 0

    log_rs = []
    log_cheon_steps = []
    log_cheon_adds = []
    log_bsgs_steps = []
    log_bsgs_adds = []

    per_curve_summary = {}

    for cv in curves:
        rbits = cv["rbits"]
        p, r, a, b, P = cv["p"], cv["r"], cv["a"], cv["b"], cv["G"]
        sr = math.sqrt(r)
        c_steps_list = []
        c_adds_list = []
        b_steps_list = []
        b_adds_list = []
        c_baby_ratio = (math.isqrt(r // 2) + 1) / sr

        for t in range(cv["trials"]):
            alpha_true = det_alpha(rbits, t, r)
            Q = ec_mul(alpha_true, P, p, a)
            R = ec_mul((alpha_true * alpha_true) % r, P, p, a)

            (
                alpha_c,
                c_baby,
                c_giant,
                c_adds,
                thits,
                spur_cand,
                spur_hits,
                bcol,
            ) = solve_cheon_d2(P, Q, R, p, a, r)
            alpha_b, b_baby, b_giant, b_adds = solve_bsgs(P, Q, p, a, r)

            total_instances += 1
            total_table_hits += thits
            total_spurious_candidates += spur_cand
            total_spurious_table_hits += spur_hits
            total_baby_collisions += bcol

            if ec_mul(alpha_c, P, p, a) == Q:
                verified_Q += 1
            else:
                violations += 1
            if ec_mul((alpha_c * alpha_c) % r, P, p, a) == R:
                verified_R += 1
            else:
                violations += 1
            if alpha_b == alpha_c and alpha_c == alpha_true:
                verified_bsgs_match += 1
            else:
                violations += 1

            c_steps_list.append(c_baby + c_giant)
            c_adds_list.append(c_adds)
            b_steps_list.append(b_baby + b_giant)
            b_adds_list.append(b_adds)

        mean_c_steps = sum(c_steps_list) / len(c_steps_list)
        mean_c_adds = sum(c_adds_list) / len(c_adds_list)
        mean_b_steps = sum(b_steps_list) / len(b_steps_list)
        mean_b_adds = sum(b_adds_list) / len(b_adds_list)

        step_ratio = mean_c_steps / mean_b_steps
        add_ratio = mean_c_adds / mean_b_adds
        c_steps_over_sr = mean_c_steps / sr
        c_adds_over_sr = mean_c_adds / sr
        b_steps_over_sr = mean_b_steps / sr
        b_adds_over_sr = mean_b_adds / sr

        log_rs.append(math.log2(r))
        log_cheon_steps.append(math.log2(mean_c_steps))
        log_cheon_adds.append(math.log2(mean_c_adds))
        log_bsgs_steps.append(math.log2(mean_b_steps))
        log_bsgs_adds.append(math.log2(mean_b_adds))

        per_curve_summary[rbits] = (
            c_baby_ratio,
            c_steps_over_sr,
            b_steps_over_sr,
            step_ratio,
            c_adds_over_sr,
            b_adds_over_sr,
            add_ratio,
        )
        print(
            f"CURVE r~2^{rbits} (p={cv['pbits']}b, a={a}, b={b}, n={cv['trials']}): "
            f"baby/sr={c_baby_ratio:.4f} cheon_steps/sr={c_steps_over_sr:.4f} "
            f"bsgs_steps/sr={b_steps_over_sr:.4f} step_ratio={step_ratio:.4f} "
            f"cheon_adds/sr={c_adds_over_sr:.4f} bsgs_adds/sr={b_adds_over_sr:.4f}"
        )

    slope_c_steps = ols_slope(log_rs, log_cheon_steps)
    slope_c_adds = ols_slope(log_rs, log_cheon_adds)
    slope_b_steps = ols_slope(log_rs, log_bsgs_steps)
    slope_b_adds = ols_slope(log_rs, log_bsgs_adds)

    mean_step_ratio = sum(v[3] for v in per_curve_summary.values()) / len(per_curve_summary)
    mean_baby_over_sr = sum(v[0] for v in per_curve_summary.values()) / len(per_curve_summary)
    mean_c_steps_over_sr = sum(v[1] for v in per_curve_summary.values()) / len(per_curve_summary)
    mean_b_steps_over_sr = sum(v[2] for v in per_curve_summary.values()) / len(per_curve_summary)
    mean_c_adds_over_sr = sum(v[4] for v in per_curve_summary.values()) / len(per_curve_summary)
    mean_b_adds_over_sr = sum(v[5] for v in per_curve_summary.values()) / len(per_curve_summary)

    elapsed = time.perf_counter() - t0
    print(f"LOCAL_WALL_SECONDS: {elapsed:.2f}")
    print(
        f"SLOPES (log2 vs log2 r): cheon_steps={slope_c_steps:.4f}, "
        f"cheon_adds={slope_c_adds:.4f}, bsgs_steps={slope_b_steps:.4f}, "
        f"bsgs_adds={slope_b_adds:.4f}"
    )

    ok = (
        violations == 0
        and total_instances == 77
        and verified_Q == total_instances
        and verified_R == total_instances
        and verified_bsgs_match == total_instances
        and total_spurious_table_hits == 0
        and abs(mean_baby_over_sr - math.sqrt(0.5)) < 0.01
        and 0.48 <= slope_c_steps <= 0.52
        and 0.48 <= slope_c_adds <= 0.52
        and 0.48 <= slope_b_adds <= 0.52
    )

    result = {
        "ok": ok,
        "violations": violations,
        "curves_certified": len(curves),
        "total_instances": total_instances,
        "verified_alpha_P_eq_Q": verified_Q,
        "verified_alpha2_P_eq_R": verified_R,
        "verified_bsgs_match": verified_bsgs_match,
        "sqrt_half_ref": round(math.sqrt(0.5), 6),
        "mean_cheon_baby_over_sqrt_r": round(mean_baby_over_sr, 6),
        "mean_cheon_steps_over_sqrt_r": round(mean_c_steps_over_sr, 6),
        "mean_bsgs_steps_over_sqrt_r": round(mean_b_steps_over_sr, 6),
        "mean_cheon_over_bsgs_step_ratio": round(mean_step_ratio, 6),
        "mean_cheon_adds_over_sqrt_r": round(mean_c_adds_over_sr, 6),
        "mean_bsgs_adds_over_sqrt_r": round(mean_b_adds_over_sr, 6),
        "r20_step_ratio": round(per_curve_summary[20][3], 6),
        "r24_step_ratio": round(per_curve_summary[24][3], 6),
        "r28_step_ratio": round(per_curve_summary[28][3], 6),
        "r32_step_ratio": round(per_curve_summary[32][3], 6),
        "r36_step_ratio": round(per_curve_summary[36][3], 6),
        "r40_step_ratio": round(per_curve_summary[40][3], 6),
        "r20_cheon_adds_over_sqrt_r": round(per_curve_summary[20][4], 6),
        "r40_cheon_adds_over_sqrt_r": round(per_curve_summary[40][4], 6),
        "r20_bsgs_adds_over_sqrt_r": round(per_curve_summary[20][5], 6),
        "r40_bsgs_adds_over_sqrt_r": round(per_curve_summary[40][5], 6),
        "slope_cheon_steps_vs_r": round(slope_c_steps, 6),
        "slope_cheon_adds_vs_r": round(slope_c_adds, 6),
        "slope_bsgs_adds_vs_r": round(slope_b_adds, 6),
        "total_table_hits": total_table_hits,
        "total_spurious_sign_candidates": total_spurious_candidates,
        "total_spurious_table_hits": total_spurious_table_hits,
        "total_baby_self_collisions": total_baby_collisions,
        "auxiliary_input_scope_only": True,
        "no_sub_sqrt_standard_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
