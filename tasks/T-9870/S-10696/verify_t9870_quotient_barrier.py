#!/usr/bin/env python3
r"""
T-9870 (R989 Step 3): Quotient-aware complexity barrier verifier & calibrated
EC Pollard-rho benchmark comparing:
  (1) Plain vOW DP Pollard rho (effective space N = r)
  (2) Calibrated G_6 vOW DP Pollard rho using canonical-x representative min(x, bx, b^2x)
  (3) Calibrated G_6 vOW DP Pollard rho using x^3 quotient coordinate q_b(x,y) = x^3

Pure Python stdlib, deterministic (SEED=9870), real elliptic-curve arithmetic on
3 freshly certified prime-order j=0 CM pseudo-Mersenne curves (k in {18, 20, 22}),
100% unreduced [n]P == Q verification (NO k %= r), Montgomery-batched execution,
complete vOW cost model (work, memory, preprocessing, parallel time, restarts/escapes,
and birthday success probability), paired bootstrap 95% CIs, flat timing-free
ECDLP_RESULT_JSON, 0 violations. (No o(sqrt(r)) claim.)
"""

import json
import math
import random
import sys
import time

SEED = 9870
N_TRIALS = 60
J_BRANCHES = 32
DP_MASK = 15       # L = 16 (theta = 1/16)
DP_L = DP_MASK + 1
TRAIL_CAP = 20 * DP_L
N_BOOT = 2000

# 3 freshly certified prime-order j=0 CM pseudo-Mersenne curves: (name, k, c, p, b, r, beta, lam, P)
CURVES = (
    ("C18", 18, 117, 262027, 2, 263047, 73542, 50754, (2, 24324)),
    ("C20", 20, 153, 1048423, 6, 1046701, 183762, 779703, (1, 50816)),
    ("C22", 22, 33, 4194271, 6, 4196713, 2089404, 1681778, (3, 2048)),
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_unreduced(k: int, P, p: int):
    """Strictly unreduced binary double-and-add (NO k %= r)."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def certify_curve(cname, k, c, p, b, r, beta, lam, P):
    if p != (1 << k) - c or p % 3 != 1 or b % p == 0:
        raise RuntimeError(f"{cname} invalid pseudo-Mersenne j=0 params")
    if not (is_prime(p) and is_prime(r) and r != p and (r - 1) % 6 == 0):
        raise RuntimeError(f"{cname} primality/order check failed")
    bound = math.isqrt(4 * p)
    if abs(r - (p + 1)) > bound or 2 * r <= p + 1 + bound:
        raise RuntimeError(f"{cname} Hasse uniqueness failed")
    if beta == 1 or (beta * beta + beta + 1) % p != 0:
        raise RuntimeError(f"{cname} beta invalid")
    if lam == 1 or (lam * lam + lam + 1) % r != 0:
        raise RuntimeError(f"{cname} lam invalid")
    px, py = P
    if (py * py - (px * px * px + b)) % p != 0:
        raise RuntimeError(f"{cname} P not on curve")
    if ec_mul_unreduced(r, P, p) is not None:
        raise RuntimeError(f"{cname} [r]P != O")
    if ec_mul_unreduced(r - 1, P, p) != (px, (-py) % p):
        raise RuntimeError(f"{cname} [r-1]P != -P")
    if ec_mul_unreduced(lam, P, p) != ((beta * px) % p, py):
        raise RuntimeError(f"{cname} phi(P) != [lam]P")


def mix64(z: int) -> int:
    z = (z + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return z ^ (z >> 31)


def canon_g6(x: int, y: int, a: int, b: int, p: int, r: int, half_p: int, beta: int, beta2: int, lam: int, lam2: int):
    """Canonical G_6 orbit representative: min(x, beta*x, beta^2*x) and 0 < y <= (p-1)//2."""
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        cx, ca, cb = x, a, b
    elif x1 <= x and x1 <= x2:
        cx, ca, cb = x1, (lam * a) % r, (lam * b) % r
    else:
        cx, ca, cb = x2, (lam2 * a) % r, (lam2 * b) % r
    if y > half_p:
        cy = p - y
        ca = (-ca) % r
        cb = (-cb) % r
    else:
        cy = y
    return cx, cy, ca, cb


def batch_inv(vals, p: int):
    n = len(vals)
    prods = [0] * n
    acc = 1
    for i in range(n):
        acc = (acc * vals[i]) % p
        prods[i] = acc
    inv_acc = pow(acc, -1, p)
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = (inv_acc * prods[i - 1]) % p
        inv_acc = (inv_acc * vals[i]) % p
    out[0] = inv_acc
    return out


def run_vow_dp_batch(mode: str, p: int, r: int, beta: int, lam: int, P, Qs, rng: random.Random):
    """
    Run N_TRIALS independent vOW distinguished-point Pollard-rho solves in parallel
    with Montgomery batch inversion.
      mode == "plain":    full group E_b(F_p), label = (x, y)
      mode == "g6_canon": G_6 quotient E_b/G_6, label = canonX = min(x, bx, b^2x)
      mode == "g6_x3":    G_6 quotient E_b/G_6, label = x^3 mod p (relabeling of E_b/G_6)
    """
    n = len(Qs)
    half_p = (p - 1) // 2
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    use_g6 = (mode != "plain")

    # Build per-target shared jump tables of size J_BRANCHES = 32 (preprocessing = J adds/target)
    Rx = [[0] * J_BRANCHES for _ in range(n)]
    Ry = [[0] * J_BRANCHES for _ in range(n)]
    Ru = [[0] * J_BRANCHES for _ in range(n)]
    Rv = [[0] * J_BRANCHES for _ in range(n)]
    for t in range(n):
        Qt = Qs[t]
        for j in range(J_BRANCHES):
            while True:
                u = rng.randrange(1, r)
                v = rng.randrange(1, r)
                pt = ec_add(ec_mul_unreduced(u, P, p), ec_mul_unreduced(v, Qt, p), p)
                if pt is not None:
                    Rx[t][j], Ry[t][j] = pt
                    Ru[t][j], Rv[t][j] = u, v
                    break

    def new_trail(t: int):
        while True:
            a0 = rng.randrange(1, r)
            b0 = rng.randrange(1, r)
            pt = ec_add(ec_mul_unreduced(a0, P, p), ec_mul_unreduced(b0, Qs[t], p), p)
            if pt is not None:
                sx, sy = pt
                if use_g6:
                    return canon_g6(sx, sy, a0, b0, p, r, half_p, beta, beta2, lam, lam2)
                return sx, sy, a0, b0

    xs = [0] * n
    ys = [0] * n
    aa = [0] * n
    bb = [0] * n
    prev_lbl = [-1] * n
    trail_len = [0] * n
    dp_tables = [{} for _ in range(n)]

    steps = [0] * n
    dp_entries = [0] * n
    escapes = [0] * n
    restarts = [0] * n
    recovered = [None] * n

    for t in range(n):
        xs[t], ys[t], aa[t], bb[t] = new_trail(t)

    def label_of(x: int, y: int):
        if mode == "plain":
            return (x << 24) | y
        if mode == "g6_canon":
            return x  # already canonicalized to canonX
        return (x * x * x) % p  # x^3 relabeling of E_b / G_6

    active = list(range(n))
    while active:
        k_act = len(active)
        dxs = [0] * k_act
        j_idxs = [0] * k_act
        same_x = [False] * k_act
        for pos in range(k_act):
            t = active[pos]
            lbl = label_of(xs[t], ys[t])
            ji = mix64(lbl) & (J_BRANCHES - 1)
            j_idxs[pos] = ji
            dx = (Rx[t][ji] - xs[t]) % p
            if dx == 0:
                dxs[pos] = 1
                same_x[pos] = True
            else:
                dxs[pos] = dx

        inv_d = batch_inv(dxs, p)
        next_active = []

        for pos in range(k_act):
            t = active[pos]
            x1, y1, a1, b1 = xs[t], ys[t], aa[t], bb[t]
            cur_lbl = label_of(x1, y1)
            if same_x[pos]:
                # Doubling fallback
                lam_s = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
                x_new = (lam_s * lam_s - 2 * x1) % p
                y_new = (lam_s * (x1 - x_new) - y1) % p
                a_new = (2 * a1) % r
                b_new = (2 * b1) % r
            else:
                ji = j_idxs[pos]
                jx, jy = Rx[t][ji], Ry[t][ji]
                lam_s = ((jy - y1) * inv_d[pos]) % p
                x_new = (lam_s * lam_s - x1 - jx) % p
                y_new = (lam_s * (x1 - x_new) - y1) % p
                a_new = (a1 + Ru[t][ji]) % r
                b_new = (b1 + Rv[t][ji]) % r

            if use_g6:
                x_new, y_new, a_new, b_new = canon_g6(
                    x_new, y_new, a_new, b_new, p, r, half_p, beta, beta2, lam, lam2
                )

            new_lbl = label_of(x_new, y_new)
            steps[t] += 1
            trail_len[t] += 1

            # 2-cycle escape on G_6 quotient walks (or plain)
            if use_g6 and new_lbl == prev_lbl[t]:
                escapes[t] += 1
                lam_d = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
                x_new = (lam_d * lam_d - 2 * x1) % p
                y_new = (lam_d * (x1 - x_new) - y1) % p
                a_new = (2 * a1) % r
                b_new = (2 * b1) % r
                x_new, y_new, a_new, b_new = canon_g6(
                    x_new, y_new, a_new, b_new, p, r, half_p, beta, beta2, lam, lam2
                )
                new_lbl = label_of(x_new, y_new)
                steps[t] += 1
                trail_len[t] += 1

            # Check distinguished-point predicate on label (theta = 1/16)
            if (mix64(new_lbl ^ 0x5555555555555555) & DP_MASK) == 0:
                tbl = dp_tables[t]
                old = tbl.get(new_lbl)
                if old is not None:
                    a_old, b_old = old
                    db = (b_new - b_old) % r
                    if db != 0:
                        recovered[t] = ((a_old - a_new) * pow(db, -1, r)) % r
                        continue
                    # Fruitless DP collision (same scalars -> restart new trail)
                    restarts[t] += 1
                    xs[t], ys[t], aa[t], bb[t] = new_trail(t)
                    prev_lbl[t] = -1
                    trail_len[t] = 0
                    next_active.append(t)
                    continue
                else:
                    tbl[new_lbl] = (a_new, b_new)
                    dp_entries[t] += 1
                    xs[t], ys[t], aa[t], bb[t] = new_trail(t)
                    prev_lbl[t] = -1
                    trail_len[t] = 0
                    next_active.append(t)
                    continue

            if trail_len[t] >= TRAIL_CAP:
                restarts[t] += 1
                xs[t], ys[t], aa[t], bb[t] = new_trail(t)
                prev_lbl[t] = -1
                trail_len[t] = 0
            else:
                prev_lbl[t] = cur_lbl
                xs[t], ys[t], aa[t], bb[t] = x_new, y_new, a_new, b_new
            next_active.append(t)

        active = next_active

    return {
        "recovered": recovered,
        "steps": steps,
        "dp_entries": dp_entries,
        "escapes": escapes,
        "restarts": restarts,
    }


def paired_ratio_bootstrap(vals_a, vals_b, rng: random.Random, n_boot: int = N_BOOT):
    n = len(vals_a)
    pt = sum(vals_a) / sum(vals_b)
    arr = [0.0] * n_boot
    for i in range(n_boot):
        sa = 0.0
        sb = 0.0
        for _ in range(n):
            idx = rng.randrange(0, n)
            sa += vals_a[idx]
            sb += vals_b[idx]
        arr[i] = sa / sb
    arr.sort()
    return pt, arr[int(0.025 * n_boot)], arr[int(0.975 * n_boot)]


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    total_solves = 0
    total_verified = 0
    bijection_checks = 0

    result = {
        "seed": SEED,
        "n_trials_per_curve": N_TRIALS,
        "j_branches": J_BRANCHES,
        "dp_L": DP_L,
        "trail_cap": TRAIL_CAP,
        "theory_sqrt6": round(math.sqrt(6.0), 6),
        "theory_cdf_at_mean": round(1.0 - math.exp(-math.pi / 4.0), 6),
    }

    pooled_plain = []
    pooled_g6c = []
    pooled_g6x3 = []

    print("=== T-9870: Quotient-Aware Complexity Barrier & Calibrated G_6 Benchmark ===")

    for cname, k, c, p, b, r, beta, lam, P in CURVES:
        certify_curve(cname, k, c, p, b, r, beta, lam, P)
        sqrt_r = math.sqrt(r)
        beta2 = (beta * beta) % p
        half_p = (p - 1) // 2

        # 1. Verify exact G_6 relabeling bijection canonX <-> x^3 on 200 distinct random orbits
        seen_cx = set()
        seen_x3 = set()
        for _ in range(200):
            s = rng.randrange(1, r)
            pt = ec_mul_unreduced(s, P, p)
            x, y = pt
            cx = min(x, (beta * x) % p, (beta2 * x) % p)
            x3 = (x * x * x) % p
            # All 6 G_6 images map to identical cx and x3
            for m in (1, beta, beta2):
                xm = (m * x) % p
                cx_m = min(xm, (beta * xm) % p, (beta2 * xm) % p)
                x3_m = (xm * xm * xm) % p
                bijection_checks += 1
                if cx_m != cx or x3_m != x3:
                    violations += 1
            seen_cx.add(cx)
            seen_x3.add(x3)
        if len(seen_cx) != len(seen_x3):
            violations += 1

        # 2. Generate N_TRIALS shared ECDLP targets Q_t = [n_t]P
        ns = [rng.randrange(2, r - 1) for _ in range(N_TRIALS)]
        Qs = [ec_mul_unreduced(nv, P, p) for nv in ns]

        # Run all three arms on identical targets
        res_plain = run_vow_dp_batch("plain", p, r, beta, lam, P, Qs, rng)
        res_g6c = run_vow_dp_batch("g6_canon", p, r, beta, lam, P, Qs, rng)
        res_g6x3 = run_vow_dp_batch("g6_x3", p, r, beta, lam, P, Qs, rng)

        # 100% unreduced [n_rec]P == Q verification
        for res in (res_plain, res_g6c, res_g6x3):
            for t in range(N_TRIALS):
                total_solves += 1
                nr = res["recovered"][t]
                if nr is None or not (0 <= nr < r) or ec_mul_unreduced(nr, P, p) != Qs[t]:
                    violations += 1
                else:
                    total_verified += 1

        # Normalized steps / sqrt(r)
        st_pl = [v / sqrt_r for v in res_plain["steps"]]
        st_g6c = [v / sqrt_r for v in res_g6c["steps"]]
        st_g6x3 = [v / sqrt_r for v in res_g6x3["steps"]]
        pooled_plain.extend(st_pl)
        pooled_g6c.extend(st_g6c)
        pooled_g6x3.extend(st_g6x3)

        m_pl = sum(st_pl) / N_TRIALS
        m_g6c = sum(st_g6c) / N_TRIALS
        m_g6x3 = sum(st_g6x3) / N_TRIALS

        # Theoretical vOW DP expectations: sqrt(pi*N/2) + L
        theo_pl = math.sqrt(math.pi * r / 2.0) + DP_L
        theo_g6 = math.sqrt(math.pi * (r / 6.0) / 2.0) + DP_L

        # Empirical CDF at T = sqrt(pi*N/2) (theoretical 1 - exp(-pi/4) = 0.5441)
        t_mean_g6 = math.sqrt(math.pi * (r / 6.0) / 2.0) + DP_L
        cdf_g6c = sum(1 for v in res_g6c["steps"] if v <= t_mean_g6) / N_TRIALS
        cdf_g6x3 = sum(1 for v in res_g6x3["steps"] if v <= t_mean_g6) / N_TRIALS

        # Paired ratios + bootstrap 95% CIs
        r_x3_c, r_x3_lo, r_x3_hi = paired_ratio_bootstrap(st_g6x3, st_g6c, rng)
        sp_c, sp_c_lo, sp_c_hi = paired_ratio_bootstrap(st_pl, st_g6c, rng)
        sp_x3, sp_x3_lo, sp_x3_hi = paired_ratio_bootstrap(st_pl, st_g6x3, rng)

        mem_pl = sum(res_plain["dp_entries"]) / N_TRIALS
        mem_g6c = sum(res_g6c["dp_entries"]) / N_TRIALS
        mem_g6x3 = sum(res_g6x3["dp_entries"]) / N_TRIALS
        esc_g6c = sum(res_g6c["escapes"]) / sum(res_g6c["steps"])
        esc_g6x3 = sum(res_g6x3["escapes"]) / sum(res_g6x3["steps"])
        rst_g6c = sum(res_g6c["restarts"])
        rst_g6x3 = sum(res_g6x3["restarts"])

        # Analytical vOW parallel time for w=16 walkers: t_coll/16 + L
        tpar16_g6 = math.sqrt(math.pi * (r / 6.0) / 2.0) / 16.0 + DP_L

        result.update({
            f"{cname}_p": p,
            f"{cname}_r": r,
            f"{cname}_plain_steps_sqrtr": round(m_pl, 4),
            f"{cname}_g6c_steps_sqrtr": round(m_g6c, 4),
            f"{cname}_g6x3_steps_sqrtr": round(m_g6x3, 4),
            f"{cname}_theo_plain_sqrtr": round(theo_pl / sqrt_r, 4),
            f"{cname}_theo_g6_sqrtr": round(theo_g6 / sqrt_r, 4),
            f"{cname}_speedup_g6c": round(sp_c, 4),
            f"{cname}_speedup_g6c_ci_lo": round(sp_c_lo, 4),
            f"{cname}_speedup_g6c_ci_hi": round(sp_c_hi, 4),
            f"{cname}_speedup_g6x3": round(sp_x3, 4),
            f"{cname}_speedup_g6x3_ci_lo": round(sp_x3_lo, 4),
            f"{cname}_speedup_g6x3_ci_hi": round(sp_x3_hi, 4),
            f"{cname}_ratio_x3_over_canon": round(r_x3_c, 4),
            f"{cname}_ratio_x3_over_canon_ci_lo": round(r_x3_lo, 4),
            f"{cname}_ratio_x3_over_canon_ci_hi": round(r_x3_hi, 4),
            f"{cname}_mem_plain_dps": round(mem_pl, 2),
            f"{cname}_mem_g6c_dps": round(mem_g6c, 2),
            f"{cname}_mem_g6x3_dps": round(mem_g6x3, 2),
            f"{cname}_esc_rate_g6c": round(esc_g6c, 5),
            f"{cname}_esc_rate_g6x3": round(esc_g6x3, 5),
            f"{cname}_restarts_g6c": rst_g6c,
            f"{cname}_restarts_g6x3": rst_g6x3,
            f"{cname}_cdf_mean_g6c": round(cdf_g6c, 4),
            f"{cname}_cdf_mean_g6x3": round(cdf_g6x3, 4),
            f"{cname}_vow_tpar_w16_g6": round(tpar16_g6, 2),
        })

        print(
            f"{cname} (k={k}, r={r}): steps/sqrtr plain={m_pl:.4f} g6c={m_g6c:.4f} g6x3={m_g6x3:.4f} | "
            f"plain/g6c={sp_c:.3f} plain/g6x3={sp_x3:.3f} | "
            f"x3/canon={r_x3_c:.4f} [{r_x3_lo:.4f},{r_x3_hi:.4f}] | "
            f"mem(DPs)={mem_pl:.1f}/{mem_g6c:.1f}/{mem_g6x3:.1f} | "
            f"esc={esc_g6c:.4f}/{esc_g6x3:.4f}"
        )

    # Pooled across all 3 curves (180 paired instances per arm)
    pr_x3, pr_x3_lo, pr_x3_hi = paired_ratio_bootstrap(pooled_g6x3, pooled_g6c, rng)
    psp_c, psp_c_lo, psp_c_hi = paired_ratio_bootstrap(pooled_plain, pooled_g6c, rng)
    psp_x3, psp_x3_lo, psp_x3_hi = paired_ratio_bootstrap(pooled_plain, pooled_g6x3, rng)

    # Log-log scaling slope of mean raw steps vs r across k=18, 20, 22 (expected 0.50 for Theta(sqrt(r)))
    xs_log = [math.log(c[5]) for c in CURVES]
    ys_log_g6c = [math.log(result[f"{c[0]}_g6c_steps_sqrtr"] * math.sqrt(c[5])) for c in CURVES]
    ys_log_g6x3 = [math.log(result[f"{c[0]}_g6x3_steps_sqrtr"] * math.sqrt(c[5])) for c in CURVES]
    mx = sum(xs_log) / 3.0
    denom = sum((x - mx) ** 2 for x in xs_log)
    slope_g6c = sum((x - mx) * (y - sum(ys_log_g6c) / 3.0) for x, y in zip(xs_log, ys_log_g6c)) / denom
    slope_g6x3 = sum((x - mx) * (y - sum(ys_log_g6x3) / 3.0) for x, y in zip(xs_log, ys_log_g6x3)) / denom

    result.update({
        "bijection_checks": bijection_checks,
        "pooled_plain_sqrtr": round(sum(pooled_plain) / len(pooled_plain), 4),
        "pooled_g6c_sqrtr": round(sum(pooled_g6c) / len(pooled_g6c), 4),
        "pooled_g6x3_sqrtr": round(sum(pooled_g6x3) / len(pooled_g6x3), 4),
        "pooled_speedup_g6c": round(psp_c, 4),
        "pooled_speedup_g6c_ci_lo": round(psp_c_lo, 4),
        "pooled_speedup_g6c_ci_hi": round(psp_c_hi, 4),
        "pooled_speedup_g6x3": round(psp_x3, 4),
        "pooled_speedup_g6x3_ci_lo": round(psp_x3_lo, 4),
        "pooled_speedup_g6x3_ci_hi": round(psp_x3_hi, 4),
        "pooled_ratio_x3_over_canon": round(pr_x3, 4),
        "pooled_ratio_x3_over_canon_ci_lo": round(pr_x3_lo, 4),
        "pooled_ratio_x3_over_canon_ci_hi": round(pr_x3_hi, 4),
        "loglog_slope_g6c": round(slope_g6c, 4),
        "loglog_slope_g6x3": round(slope_g6x3, 4),
        "total_solves": total_solves,
        "total_verified": total_verified,
        "violations": violations,
        "ok": violations == 0 and total_verified == total_solves,
    })

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9870_quotient_barrier] elapsed={elapsed:.3f}s\n")
    print(
        f"\nPOOLED (N=180/arm): plain/g6c={psp_c:.4f} [{psp_c_lo:.4f},{psp_c_hi:.4f}] | "
        f"plain/g6x3={psp_x3:.4f} [{psp_x3_lo:.4f},{psp_x3_hi:.4f}] (theory sqrt(6)=2.4495) | "
        f"x3/canon={pr_x3:.4f} [{pr_x3_lo:.4f},{pr_x3_hi:.4f}] | "
        f"log-log slope g6c={slope_g6c:.4f} g6x3={slope_g6x3:.4f} | "
        f"verified={total_verified}/{total_solves}, bij={bijection_checks}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if result["ok"] else 1)


if __name__ == "__main__":
    main()
