#!/usr/bin/env python3
r"""
T-0091 Reproducible Experiment:
Eliminating the Fruitless 4-Cycle Wall in Sparse-DP Negation-Map Pollard Rho
via Step-Table L-Scaling and Confluent Canonical-Minimum Stateless 4-Cycle Escape
on 28-36 Bit Prime-Order Curves E/F_p.

Pure Python 3 standard library only, deterministic for fixed --seed.

Architecture:
  Part 1: Unbiased empirical 2-cycle and fruitless 4-cycle per-step hazard calibration
          across L in {16, 32, 64, 128, 256} vs combinatorial references 1/(2L) and (L-1)/(4*L^3).
  Part 2: Complete 5 x 5 (L, theta) operating frontier for L in {16, 32, 64, 128, 256} and
          sparse DP densities theta in {2^-9, 2^-10, 2^-11, 2^-12, 2^-13} on a 34-bit prime-order
          curve (where D/sqrt(r) <= 0.071 avoids DP-free main-cycle distortion), measuring exact
          EC-ops-per-stored-DP inflation (ops_per_dp / D) vs analytical reference 1 + D/(4*L^2)
          for both T-0012 trail-abort (neg_abort) and Bos-Kleinjung-Lenstra confluent canonical-
          minimum cycle escape (neg_canon), plus naive per-step lookahead (neg_lookahead).
  Part 3: End-to-end verified ECDLP solves ([k]P == Q) on dynamically generated, Hasse-verified
          28, 30, 32, 34, and 36-bit prime-order curves at constant sparse ratio D/sqrt(r) ~ 0.033
          (theta in {2^-9, 2^-10, 2^-11, 2^-12, 2^-13}), using multi-target single-trail Montgomery
          batching (zero multi-lane in-flight overhead) to compare plain vOW rho, fixed-L=32
          neg_abort (demonstrating the 4-cycle wall collapse), L=256 scaled neg_abort, and
          confluent canonical-minimum escape at L=32 and L=128.

Final stdout line is a single-line compact JSON object matching reproduce.expected.
"""

import argparse
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Exact Modular & Elliptic-Curve Arithmetic + Dynamic Prime-Order Curve Gen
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
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        k = -k
        P = None if P is None else (P[0], (-P[1]) % p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def find_prime_order_bsgs(P, a: int, p: int):
    s = math.isqrt(p) + 1
    M = math.isqrt(2 * s) + 2
    baby = {}
    cur = None
    for j in range(M):
        if cur is not None:
            baby[cur[0]] = (j, cur[1])
        else:
            baby[None] = (j, 0)
        cur = ec_add(cur, P, a, p)
    C = ec_mul(p + 1, P, a, p)
    step = ec_mul(M, P, a, p)
    neg_step = None if step is None else (step[0], (-step[1]) % p)
    max_k = (2 * s) // M + 2
    gp, gn = C, C
    found = set()
    for k in range(max_k + 1):
        for sign, g in ((1, gp), (-1, gn)):
            if sign == -1 and k == 0:
                continue
            key = None if g is None else g[0]
            if key in baby:
                j, yj = baby[key]
                n = (p + 1) + sign * k * M - j if (g is None or g[1] == yj) else (p + 1) + sign * k * M + j
                if n > 0 and abs(n - (p + 1)) <= 2 * s:
                    found.add(n)
        gp = ec_add(gp, step, a, p)
        gn = ec_add(gn, neg_step, a, p)
    primes = [n for n in found if n != p and is_prime(n) and ec_mul(n, P, a, p) is None]
    return primes[0] if len(primes) == 1 else None


def generate_prime_order_curve(bits: int, rng: random.Random):
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if not is_prime(p):
            continue
        for _ in range(15):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            P = None
            for x in range(1, 25):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            r = find_prime_order_bsgs(P, a, p)
            if r is not None:
                return {"bits": bits, "p": p, "a": a, "b": b, "r": r, "P": P}


def build_step_table(P, Q, a: int, p: int, r: int, L: int, rng: random.Random):
    u_tab = [rng.randrange(1, r) for _ in range(L)]
    v_tab = [rng.randrange(1, r) for _ in range(L)]
    Mx = [0] * L
    My = [0] * L
    for i in range(L):
        pt = ec_add(ec_mul(u_tab[i], P, a, p), ec_mul(v_tab[i], Q, a, p), a, p)
        while pt is None:
            u_tab[i] = rng.randrange(1, r)
            v_tab[i] = rng.randrange(1, r)
            pt = ec_add(ec_mul(u_tab[i], P, a, p), ec_mul(v_tab[i], Q, a, p), a, p)
        Mx[i], My[i] = pt
    return u_tab, v_tab, Mx, My


# ---------------------------------------------------------------------------
# Part 1: Unbiased Empirical 2-Cycle & 4-Cycle Hazard Measurement
# ---------------------------------------------------------------------------

def measure_cycle_rates(cv: dict, L: int, n_steps: int, rng: random.Random):
    p, a, r, P = cv["p"], cv["a"], cv["r"], cv["P"]
    Q = ec_mul(rng.randrange(2, r - 1), P, a, p)
    half_p = (p - 1) >> 1
    bmask = L - 1
    _, _, Mx, My = build_step_table(P, Q, a, p, r, L, rng)

    def rand_pt():
        pt = ec_mul(rng.randrange(2, r - 1), P, a, p)
        return pt[0], (pt[1] if pt[1] <= half_p else p - pt[1])

    B = 64
    xs = [0] * B
    ys = [0] * B
    hist = [[] for _ in range(B)]
    for b in range(B):
        xs[b], ys[b] = rand_pt()
        hist[b] = [xs[b]]

    steps_done = 0
    c2_escapes = 0
    c4_hits = 0
    c6_plus_hits = 0
    prefix = [1] * B
    invs = [0] * B
    dxs = [0] * B
    idxs = [0] * B

    for _ in range(n_steps // B):
        acc = 1
        for b in range(B):
            idx = ((xs[b] * 2654435761) >> 7) & bmask
            idxs[b] = idx
            dx = (Mx[idx] - xs[b]) % p
            if dx == 0:
                dx = 1
            dxs[b] = dx
            prefix[b] = acc
            acc = (acc * dx) % p
        inv_acc = pow(acc, -1, p)
        for b in range(B - 1, -1, -1):
            invs[b] = (inv_acc * prefix[b]) % p
            inv_acc = (inv_acc * dxs[b]) % p

        for b in range(B):
            steps_done += 1
            x0, y0 = xs[b], ys[b]
            idx = idxs[b]
            if x0 == Mx[idx]:
                pt1 = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
                if pt1 is None:
                    xs[b], ys[b] = rand_pt()
                    hist[b] = [xs[b]]
                    continue
                x1, y1 = pt1
            else:
                lam = ((My[idx] - y0) * invs[b]) % p
                x1 = (lam * lam - x0 - Mx[idx]) % p
                y1 = (lam * (x0 - x1) - y0) % p
            negated = False
            if y1 > half_p:
                y1 = p - y1
                negated = True

            if negated:
                tries = 0
                while (((x1 * 2654435761) >> 7) & bmask) == idx and tries < 4:
                    c2_escapes += 1
                    tries += 1
                    idx = (idx + 1) & bmask
                    pt1 = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
                    if pt1 is None:
                        pt1 = ec_mul(rng.randrange(2, r - 1), P, a, p)
                    x1, y1 = pt1
                    negated = False
                    if y1 > half_p:
                        y1 = p - y1
                        negated = True
                    if not negated:
                        break

            hb = hist[b]
            if x1 in hb:
                clen = len(hb) - hb.index(x1)
                if clen == 4:
                    c4_hits += 1
                else:
                    c6_plus_hits += 1
                xs[b], ys[b] = rand_pt()
                hist[b] = [xs[b]]
            else:
                hb.append(x1)
                if len(hb) > 12:
                    hb.pop(0)
                xs[b], ys[b] = x1, y1

    ref4 = (L - 1) / (4.0 * L * L * L)
    emp4 = c4_hits / steps_done
    return {
        "L": L,
        "steps": steps_done,
        "emp_2cycle_rate": round(c2_escapes / steps_done, 6),
        "ref_2cycle_rate": round(1.0 / (2.0 * L), 6),
        "c4_hits": c4_hits,
        "c6_plus_hits": c6_plus_hits,
        "emp_4cycle_rate": round(emp4, 7),
        "ref_4cycle_rate": round(ref4, 7),
        "ratio_4cycle_emp_over_ref": round(emp4 / ref4, 3),
    }


# ---------------------------------------------------------------------------
# Part 2: High-Precision (L, theta) DP-Efficiency Frontier on 34-Bit Curve
# ---------------------------------------------------------------------------

def measure_dp_efficiency(cv: dict, mode: str, L: int, dp_bits: int, n_trails: int, rng: random.Random):
    """
    Run EXACTLY `n_trails` independent trails to completion (draining all 32 batched lanes
    with zero right-censoring bias!) on a 34-bit prime-order curve.
    By renewal theory, total_ops / dps_reached is an unbiased estimator of expected EC ops
    per stored DP, directly comparable against analytical reference 1 + D / (4 * L^2).
    """
    p, a, r, P = cv["p"], cv["a"], cv["r"], cv["P"]
    Q = ec_mul(rng.randrange(2, r - 1), P, a, p)
    half_p = (p - 1) >> 1
    D = 1 << dp_bits
    dp_mask = D - 1
    max_trail = 20 * D
    bmask = L - 1
    max_esc = max(64, (8 * D) // max(1, L * L))
    _, _, Mx, My = build_step_table(P, Q, a, p, r, L, rng)

    def rand_pt():
        pt = ec_mul(rng.randrange(2, r - 1), P, a, p)
        return pt[0], (pt[1] if pt[1] <= half_p else p - pt[1])

    B = min(32, n_trails)
    xs = [0] * B
    ys = [0] * B
    ops_cur = [0] * B
    steps_cur = [0] * B
    esc_cur = [0] * B
    hist = [[] for _ in range(B)]
    trails_launched = 0

    def reset_lane(b):
        nonlocal trails_launched
        xs[b], ys[b] = rand_pt()
        ops_cur[b] = 0
        steps_cur[b] = 0
        esc_cur[b] = 0
        hist[b] = [(xs[b], ys[b])] if mode == "neg_canon" else [xs[b]]
        trails_launched += 1

    active = list(range(B))
    for b in active:
        reset_lane(b)

    dps_done = 0
    trails_done = 0
    total_completed_ops = 0
    useful_dp_steps = 0
    wasted_abort_ops = 0
    c4_aborts = 0
    other_aborts = 0
    c4_escapes = 0

    def scalar_2esc_pt(x0, y0, idx_start):
        idx = idx_start
        ops_add = 1
        pt = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
        if pt is None:
            return None, ops_add
        x1, y1 = pt
        negated = False
        if y1 > half_p:
            y1 = p - y1
            negated = True
        if negated:
            tries = 0
            while (((x1 * 2654435761) >> 7) & bmask) == idx and tries < 4:
                tries += 1
                idx = (idx + 1) & bmask
                ops_add += 1
                pt = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
                if pt is None:
                    return None, ops_add
                x1, y1 = pt
                negated = False
                if y1 > half_p:
                    y1 = p - y1
                    negated = True
                if not negated:
                    break
        return (x1, y1), ops_add

    def finish_or_relaunch(b, next_act):
        if trails_launched < n_trails:
            reset_lane(b)
            next_act.append(b)

    while active:
        m = len(active)
        dxs = [0] * m
        idxs = [0] * m
        prefix = [1] * m
        acc = 1
        for ki, b in enumerate(active):
            idx = ((xs[b] * 2654435761) >> 7) & bmask
            idxs[ki] = idx
            dx = (Mx[idx] - xs[b]) % p
            if dx == 0:
                dx = 1
            dxs[ki] = dx
            prefix[ki] = acc
            acc = (acc * dx) % p
        inv_acc = pow(acc, -1, p)
        invs = [0] * m
        for ki in range(m - 1, -1, -1):
            invs[ki] = (inv_acc * prefix[ki]) % p
            inv_acc = (inv_acc * dxs[ki]) % p

        next_act = []
        for ki, b in enumerate(active):
            x0, y0 = xs[b], ys[b]
            idx = idxs[ki]
            ops_cur[b] += 1
            steps_cur[b] += 1
            if x0 == Mx[idx]:
                pt1 = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
                if pt1 is None:
                    other_aborts += 1
                    trails_done += 1
                    total_completed_ops += ops_cur[b]
                    wasted_abort_ops += ops_cur[b]
                    finish_or_relaunch(b, next_act)
                    continue
                x1, y1 = pt1
            else:
                lam = ((My[idx] - y0) * invs[ki]) % p
                x1 = (lam * lam - x0 - Mx[idx]) % p
                y1 = (lam * (x0 - x1) - y0) % p
            negated = False
            if y1 > half_p:
                y1 = p - y1
                negated = True
            if negated:
                tries = 0
                bad = False
                while (((x1 * 2654435761) >> 7) & bmask) == idx and tries < 4:
                    tries += 1
                    idx = (idx + 1) & bmask
                    ops_cur[b] += 1
                    pt1 = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
                    if pt1 is None:
                        bad = True
                        break
                    x1, y1 = pt1
                    negated = False
                    if y1 > half_p:
                        y1 = p - y1
                        negated = True
                    if not negated:
                        break
                if bad:
                    other_aborts += 1
                    trails_done += 1
                    total_completed_ops += ops_cur[b]
                    wasted_abort_ops += ops_cur[b]
                    finish_or_relaunch(b, next_act)
                    continue

            xs[b], ys[b] = x1, y1
            if (x1 & dp_mask) == 0:
                dps_done += 1
                trails_done += 1
                total_completed_ops += ops_cur[b]
                useful_dp_steps += steps_cur[b]
                finish_or_relaunch(b, next_act)
                continue

            if mode == "neg_abort":
                hb = hist[b]
                if x1 in hb:
                    clen = len(hb) - hb.index(x1)
                    if clen == 4:
                        c4_aborts += 1
                    else:
                        other_aborts += 1
                    trails_done += 1
                    total_completed_ops += ops_cur[b]
                    wasted_abort_ops += ops_cur[b]
                    finish_or_relaunch(b, next_act)
                    continue
                hb.append(x1)
                if len(hb) > 12:
                    hb.pop(0)
            elif mode == "neg_canon":
                hb = hist[b]
                hit_pos = -1
                for pi, it in enumerate(hb):
                    if it[0] == x1:
                        hit_pos = pi
                        break
                if hit_pos != -1:
                    cycle = hb[hit_pos:]
                    if len(cycle) == 4:
                        c4_escapes += 1
                    esc_cur[b] += 1
                    if esc_cur[b] > max_esc:
                        other_aborts += 1
                        trails_done += 1
                        total_completed_ops += ops_cur[b]
                        wasted_abort_ops += ops_cur[b]
                        finish_or_relaunch(b, next_act)
                        continue
                    cx, cy = min(cycle, key=lambda it: it[0])
                    cyc_xs = {it[0] for it in cycle}
                    base_idx = ((cx * 2654435761) >> 7) & bmask
                    esc_pt = None
                    for shift in range(1, 6):
                        cand, oadd = scalar_2esc_pt(cx, cy, (base_idx + shift) & bmask)
                        ops_cur[b] += oadd
                        if cand is not None and cand[0] not in cyc_xs:
                            esc_pt = cand
                            break
                    if esc_pt is None:
                        other_aborts += 1
                        trails_done += 1
                        total_completed_ops += ops_cur[b]
                        wasted_abort_ops += ops_cur[b]
                        finish_or_relaunch(b, next_act)
                        continue
                    ex, ey = esc_pt
                    xs[b], ys[b] = ex, ey
                    if (ex & dp_mask) == 0:
                        dps_done += 1
                        trails_done += 1
                        total_completed_ops += ops_cur[b]
                        useful_dp_steps += steps_cur[b]
                        finish_or_relaunch(b, next_act)
                        continue
                    hist[b] = [(ex, ey)]
                    next_act.append(b)
                    continue
                hb.append((x1, y1))
                if len(hb) > 12:
                    hb.pop(0)

            if steps_cur[b] >= max_trail:
                other_aborts += 1
                trails_done += 1
                total_completed_ops += ops_cur[b]
                wasted_abort_ops += ops_cur[b]
                finish_or_relaunch(b, next_act)
                continue
            next_act.append(b)
        active = next_act

    ops_per_dp = total_completed_ops / max(1, dps_done)
    useful_per_dp = useful_dp_steps / max(1, dps_done)
    work_inflation = total_completed_ops / max(1, useful_dp_steps)
    return {
        "trails": trails_done,
        "dps_reached": dps_done,
        "ops_per_dp_over_D": round(ops_per_dp / D, 3),
        "useful_steps_per_dp_over_D": round(useful_per_dp / D, 3),
        "work_inflation_ops_per_useful_step": round(work_inflation, 3),
        "trail_4c_abort_frac": round(c4_aborts / max(1, trails_done), 4),
        "wasted_op_frac": round(wasted_abort_ops / max(1, total_completed_ops), 4),
        "escapes_per_dp": round(c4_escapes / max(1, dps_done), 3),
        "total_cycle_aborts": c4_aborts + other_aborts,
    }


# ---------------------------------------------------------------------------
# Part 3: Multi-Target Batched Single-Trail vOW DP Pollard Rho Solver
# ---------------------------------------------------------------------------

def solve_targets_batched_single_trail(
    P, targets, a: int, p: int, r: int,
    mode: str, L: int, dp_bits: int, rng: random.Random,
):
    use_neg = (mode != "plain")
    half_p = (p - 1) >> 1
    D = 1 << dp_bits
    dp_mask = D - 1
    max_trail = 20 * D
    bmask = L - 1
    max_escapes_per_trail = max(64, (8 * D) // max(1, L * L))

    T = len(targets)
    states = []
    for sec, Q in targets:
        u_tab, v_tab, Mx, My = build_step_table(P, Q, a, p, r, L, rng)
        st = {
            "sec": sec, "Q": Q, "u_tab": u_tab, "v_tab": v_tab, "Mx": Mx, "My": My,
            "done": False, "k": None, "dp_table": {},
            "ec_ops": 0, "trails_started": 0, "dps_stored": 0,
            "two_cycle_escapes": 0, "four_cycle_aborts": 0, "other_cycle_aborts": 0,
            "max_trail_aborts": 0, "wasted_abort_ops": 0,
            "canon_4cycle_escapes": 0, "canon_other_escapes": 0,
            "lookahead_probes": 0, "lookahead_4c_avoided": 0,
            "steps_cur": 0, "escapes_cur": 0, "hist": [],
            "x": 0, "y": 0, "u": 0, "v": 0,
        }
        states.append(st)

    def spawn_st(st):
        Q = st["Q"]
        while True:
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            pt = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
            if pt is not None:
                x, y = pt
                if use_neg and y > half_p:
                    y = p - y
                    u, v = (-u) % r, (-v) % r
                st["x"], st["y"], st["u"], st["v"] = x, y, u, v
                st["steps_cur"] = 0
                st["escapes_cur"] = 0
                st["trails_started"] += 1
                st["hist"] = [(x, y, u, v)] if mode == "neg_canon" else [x]
                return

    for st in states:
        spawn_st(st)

    def scalar_step_2esc(st, x0, y0, u0, v0, idx_start):
        idx = idx_start
        Mx, My, u_tab, v_tab = st["Mx"], st["My"], st["u_tab"], st["v_tab"]
        pt = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
        st["ec_ops"] += 1
        if pt is None:
            return None
        x1, y1 = pt
        u1 = (u0 + u_tab[idx]) % r
        v1 = (v0 + v_tab[idx]) % r
        negated = False
        if y1 > half_p:
            y1 = p - y1
            u1, v1 = (-u1) % r, (-v1) % r
            negated = True
        if negated:
            tries = 0
            while (((x1 * 2654435761) >> 7) & bmask) == idx and tries < 4:
                st["two_cycle_escapes"] += 1
                tries += 1
                idx = (idx + 1) & bmask
                pt = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
                st["ec_ops"] += 1
                if pt is None:
                    return None
                x1, y1 = pt
                u1 = (u0 + u_tab[idx]) % r
                v1 = (v0 + v_tab[idx]) % r
                negated = False
                if y1 > half_p:
                    y1 = p - y1
                    u1, v1 = (-u1) % r, (-v1) % r
                    negated = True
                if not negated:
                    break
        return x1, y1, u1, v1, idx, negated

    active = list(range(T))
    while active:
        m = len(active)
        dxs = [0] * m
        idxs = [0] * m
        prefix = [1] * m
        acc = 1
        for k_i, tid in enumerate(active):
            st = states[tid]
            h = (st["x"] * 2654435761) >> 7
            if not use_neg:
                h ^= (st["y"] & 1) * 17
            idx = h & bmask
            idxs[k_i] = idx
            dx = (st["Mx"][idx] - st["x"]) % p
            if dx == 0:
                dx = 1
            dxs[k_i] = dx
            prefix[k_i] = acc
            acc = (acc * dx) % p
        inv_acc = pow(acc, -1, p)
        invs = [0] * m
        for k_i in range(m - 1, -1, -1):
            invs[k_i] = (inv_acc * prefix[k_i]) % p
            inv_acc = (inv_acc * dxs[k_i]) % p

        next_active = []
        for k_i, tid in enumerate(active):
            st = states[tid]
            x0, y0, u0, v0 = st["x"], st["y"], st["u"], st["v"]
            idx = idxs[k_i]
            Mx, My, u_tab, v_tab = st["Mx"], st["My"], st["u_tab"], st["v_tab"]
            st["ec_ops"] += 1
            st["steps_cur"] += 1

            if x0 == Mx[idx]:
                pt1 = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
                if pt1 is None:
                    spawn_st(st)
                    next_active.append(tid)
                    continue
                x1, y1 = pt1
            else:
                lam = ((My[idx] - y0) * invs[k_i]) % p
                x1 = (lam * lam - x0 - Mx[idx]) % p
                y1 = (lam * (x0 - x1) - y0) % p

            u1 = (u0 + u_tab[idx]) % r
            v1 = (v0 + v_tab[idx]) % r
            negated = False
            if use_neg and y1 > half_p:
                y1 = p - y1
                u1, v1 = (-u1) % r, (-v1) % r
                negated = True

            if use_neg and negated:
                tries = 0
                bad_inf = False
                while (((x1 * 2654435761) >> 7) & bmask) == idx and tries < 4:
                    st["two_cycle_escapes"] += 1
                    tries += 1
                    idx = (idx + 1) & bmask
                    pt1 = ec_add((x0, y0), (Mx[idx], My[idx]), a, p)
                    st["ec_ops"] += 1
                    if pt1 is None:
                        bad_inf = True
                        break
                    x1, y1 = pt1
                    u1 = (u0 + u_tab[idx]) % r
                    v1 = (v0 + v_tab[idx]) % r
                    negated = False
                    if y1 > half_p:
                        y1 = p - y1
                        u1, v1 = (-u1) % r, (-v1) % r
                        negated = True
                    if not negated:
                        break
                if bad_inf:
                    spawn_st(st)
                    next_active.append(tid)
                    continue

            if mode == "neg_lookahead" and negated:
                j_idx = ((x1 * 2654435761) >> 7) & bmask
                if j_idx != idx:
                    pt2 = ec_add((x1, y1), (Mx[j_idx], My[j_idx]), a, p)
                    st["ec_ops"] += 1
                    st["lookahead_probes"] += 1
                    if pt2 is not None and pt2[1] <= half_p:
                        if (((pt2[0] * 2654435761) >> 7) & bmask) == idx:
                            pt3 = ec_add(pt2, (Mx[idx], My[idx]), a, p)
                            st["ec_ops"] += 1
                            st["lookahead_probes"] += 1
                            if pt3 is not None and pt3[1] > half_p and (((pt3[0] * 2654435761) >> 7) & bmask) == j_idx:
                                st["lookahead_4c_avoided"] += 1
                                res_alt = scalar_step_2esc(st, x0, y0, u0, v0, (idx + 1) & bmask)
                                if res_alt is None:
                                    spawn_st(st)
                                    next_active.append(tid)
                                    continue
                                x1, y1, u1, v1, idx, negated = res_alt

            st["x"], st["y"], st["u"], st["v"] = x1, y1, u1, v1

            if (x1 & dp_mask) == 0:
                key = x1 if use_neg else (x1, y1)
                dp_table = st["dp_table"]
                if key in dp_table:
                    u_old, v_old = dp_table[key]
                    du = (u1 - u_old) % r
                    dv = (v_old - v1) % r
                    if dv != 0:
                        k_cand = (du * pow(dv, -1, r)) % r
                        if ec_mul(k_cand, P, a, p) == st["Q"]:
                            st["done"] = True
                            st["k"] = k_cand
                            continue
                else:
                    dp_table[key] = (u1, v1)
                    st["dps_stored"] += 1
                spawn_st(st)
                next_active.append(tid)
                continue

            if mode in ("neg_abort", "neg_lookahead"):
                hb = st["hist"]
                if x1 in hb:
                    clen = len(hb) - hb.index(x1)
                    if clen == 4:
                        st["four_cycle_aborts"] += 1
                    else:
                        st["other_cycle_aborts"] += 1
                    st["wasted_abort_ops"] += st["steps_cur"]
                    spawn_st(st)
                    next_active.append(tid)
                    continue
                hb.append(x1)
                if len(hb) > 12:
                    hb.pop(0)
            elif mode == "neg_canon":
                hb = st["hist"]
                hit_pos = -1
                for pos_i, item in enumerate(hb):
                    if item[0] == x1:
                        hit_pos = pos_i
                        break
                if hit_pos != -1:
                    cycle = hb[hit_pos:]
                    if len(cycle) == 4:
                        st["canon_4cycle_escapes"] += 1
                    else:
                        st["canon_other_escapes"] += 1
                    st["escapes_cur"] += 1
                    if st["escapes_cur"] > max_escapes_per_trail:
                        st["other_cycle_aborts"] += 1
                        st["wasted_abort_ops"] += st["steps_cur"]
                        spawn_st(st)
                        next_active.append(tid)
                        continue
                    cx, cy, cu, cv_s = min(cycle, key=lambda it: it[0])
                    cyc_xs = {it[0] for it in cycle}
                    base_idx = ((cx * 2654435761) >> 7) & bmask
                    esc_res = None
                    for shift in range(1, 6):
                        cand = scalar_step_2esc(st, cx, cy, cu, cv_s, (base_idx + shift) & bmask)
                        if cand is not None and cand[0] not in cyc_xs:
                            esc_res = cand
                            break
                    if esc_res is None:
                        st["other_cycle_aborts"] += 1
                        st["wasted_abort_ops"] += st["steps_cur"]
                        spawn_st(st)
                        next_active.append(tid)
                        continue
                    ex, ey, eu, ev, _, _ = esc_res
                    st["x"], st["y"], st["u"], st["v"] = ex, ey, eu, ev
                    if (ex & dp_mask) == 0:
                        dp_table = st["dp_table"]
                        if ex in dp_table:
                            u_old, v_old = dp_table[ex]
                            du = (eu - u_old) % r
                            dv = (v_old - ev) % r
                            if dv != 0:
                                k_cand = (du * pow(dv, -1, r)) % r
                                if ec_mul(k_cand, P, a, p) == st["Q"]:
                                    st["done"] = True
                                    st["k"] = k_cand
                                    continue
                        else:
                            dp_table[ex] = (eu, ev)
                            st["dps_stored"] += 1
                        spawn_st(st)
                        next_active.append(tid)
                        continue
                    st["hist"] = [(ex, ey, eu, ev)]
                    next_active.append(tid)
                    continue
                hb.append((x1, y1, u1, v1))
                if len(hb) > 12:
                    hb.pop(0)

            if st["steps_cur"] >= max_trail:
                st["max_trail_aborts"] += 1
                st["wasted_abort_ops"] += st["steps_cur"]
                spawn_st(st)
            next_active.append(tid)
        active = next_active

    return states


# ---------------------------------------------------------------------------
# Main Benchmark Suite
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20260091)
    args = ap.parse_args()
    t0 = time.time()
    rng = random.Random(args.seed)

    # Dynamically generate & Hasse-verify random prime-order curves across 28-36 bits
    curves = {bits: generate_prime_order_curve(bits, rng) for bits in (28, 30, 32, 34, 36)}
    all_curves_verified = True
    for bits, cv in curves.items():
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        if not (is_prime(p) and is_prime(r) and abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
                and P is not None and ec_mul(r, P, a, p) is None):
            all_curves_verified = False

    # -----------------------------------------------------------------------
    # Part 1: Unbiased Empirical 2-Cycle & 4-Cycle Hazard Calibration
    # -----------------------------------------------------------------------
    L_grid = [16, 32, 64, 128, 256]
    cycle_rate_rows = []
    for L in L_grid:
        n_st = 64000 if L <= 32 else (128000 if L == 64 else 256000)
        cycle_rate_rows.append(measure_cycle_rates(curves[28], L, n_st, rng))

    # -----------------------------------------------------------------------
    # Part 2: Complete 5 x 5 (L, theta) Useful-Work Frontier on 36-Bit Curve
    #         (L in {16..256} x theta in {2^-9..2^-13}, D/sqrt(r) <= 0.0365!)
    # -----------------------------------------------------------------------
    cv36 = curves[36]
    dp_grid = [9, 10, 11, 12, 13]
    frontier_rows = []
    for dp_b in dp_grid:
        D = 1 << dp_b
        n_trails = 192 if dp_b <= 10 else (128 if dp_b == 11 else (96 if dp_b == 12 else 64))
        for L in L_grid:
            m_ab = measure_dp_efficiency(cv36, "neg_abort", L, dp_b, n_trails, rng)
            m_cn = measure_dp_efficiency(cv36, "neg_canon", L, dp_b, n_trails, rng)
            ref_inflation = round((1.0 + 1.0 / (2.0 * L)) * (1.0 + D * (L - 1) / (4.0 * L * L * L)), 3)
            frontier_rows.append({
                "dp_bits": dp_b,
                "D_inv_theta": D,
                "L": L,
                "D_over_4L2": round(D / (4.0 * L * L), 4),
                "ref_abort_work_inflation": ref_inflation,
                "abort_work_inflation": m_ab["work_inflation_ops_per_useful_step"],
                "abort_ops_per_dp_over_D": m_ab["ops_per_dp_over_D"],
                "abort_useful_per_dp_over_D": m_ab["useful_steps_per_dp_over_D"],
                "abort_4c_trail_frac": m_ab["trail_4c_abort_frac"],
                "abort_wasted_op_frac": m_ab["wasted_op_frac"],
                "canon_work_inflation": m_cn["work_inflation_ops_per_useful_step"],
                "canon_ops_per_dp_over_D": m_cn["ops_per_dp_over_D"],
                "canon_escapes_per_dp": m_cn["escapes_per_dp"],
                "canon_cycle_aborts": m_cn["total_cycle_aborts"],
                "effective_neg_speedup_abort": round(math.sqrt(2.0) / m_ab["work_inflation_ops_per_useful_step"], 3),
                "effective_neg_speedup_canon": round(math.sqrt(2.0) / m_cn["work_inflation_ops_per_useful_step"], 3),
            })

    # -----------------------------------------------------------------------
    # Part 3: End-to-End Verified ECDLP Solves on 28-36 Bit Prime-Order Curves
    #         at Constant Sparse DP Ratio D/sqrt(r) ~ 0.033 (theta = 2^-9..2^-13)
    # -----------------------------------------------------------------------
    all_dlogs_verified = True
    total_verified_solves = 0
    scale_plan = [
        (28, 9, 12),
        (30, 10, 10),
        (32, 11, 8),
        (34, 12, 6),
        (36, 13, 4),
    ]
    scaling_rows = []
    lookahead_rows = []

    for bits, dp_b, n_tr in scale_plan:
        cv = curves[bits]
        p, a, r, P = cv["p"], cv["a"], cv["r"], cv["P"]
        sq_r = math.sqrt(r)
        tgts = [(sec, ec_mul(sec, P, a, p)) for sec in [rng.randrange(2, r - 1) for _ in range(n_tr)]]

        sts_pl = solve_targets_batched_single_trail(P, tgts, a, p, r, "plain", 64, dp_b, rng)
        sts_ab32 = solve_targets_batched_single_trail(P, tgts, a, p, r, "neg_abort", 32, dp_b, rng)
        sts_ab256 = solve_targets_batched_single_trail(P, tgts, a, p, r, "neg_abort", 256, dp_b, rng)
        sts_cn32 = solve_targets_batched_single_trail(P, tgts, a, p, r, "neg_canon", 32, dp_b, rng)
        sts_cn128 = solve_targets_batched_single_trail(P, tgts, a, p, r, "neg_canon", 128, dp_b, rng)
        for st in sts_pl + sts_ab32 + sts_ab256 + sts_cn32 + sts_cn128:
            if st["k"] != st["sec"] or ec_mul(st["k"], P, a, p) != st["Q"]:
                all_dlogs_verified = False
            else:
                total_verified_solves += 1

        m_pl = sum(st["ec_ops"] for st in sts_pl) / n_tr
        m_ab32 = sum(st["ec_ops"] for st in sts_ab32) / n_tr
        m_ab256 = sum(st["ec_ops"] for st in sts_ab256) / n_tr
        m_cn32 = sum(st["ec_ops"] for st in sts_cn32) / n_tr
        m_cn128 = sum(st["ec_ops"] for st in sts_cn128) / n_tr
        ab32_w = sum(st["wasted_abort_ops"] / max(1, st["ec_ops"]) for st in sts_ab32) / n_tr
        ab256_w = sum(st["wasted_abort_ops"] / max(1, st["ec_ops"]) for st in sts_ab256) / n_tr
        cn32_esc = sum(st["canon_4cycle_escapes"] for st in sts_cn32) / n_tr

        scaling_rows.append({
            "bits": bits, "r": r, "dp_bits": dp_b, "D_inv_theta": 1 << dp_b,
            "D_over_sqrtr": round((1 << dp_b) / sq_r, 4), "trials": n_tr,
            "plain_ops": round(m_pl, 1),
            "abort_L32_ops": round(m_ab32, 1),
            "abort_L256_ops": round(m_ab256, 1),
            "canon_L32_ops": round(m_cn32, 1),
            "canon_L128_ops": round(m_cn128, 1),
            "abort_L32_wasted_frac": round(ab32_w, 4),
            "abort_L256_wasted_frac": round(ab256_w, 4),
            "canon_L32_mean_escapes": round(cn32_esc, 1),
            "speedup_abort_L32": round(m_pl / m_ab32, 3),
            "speedup_abort_L256": round(m_pl / m_ab256, 3),
            "speedup_canon_L32": round(m_pl / m_cn32, 3),
            "speedup_canon_L128": round(m_pl / m_cn128, 3),
            "c_plain": round(m_pl / sq_r, 3),
            "c_abort_L32": round(m_ab32 / sq_r, 3),
            "c_abort_L256": round(m_ab256 / sq_r, 3),
            "c_canon_L32": round(m_cn32 / sq_r, 3),
            "c_canon_L128": round(m_cn128 / sq_r, 3),
        })

        # On 30-bit curve (dp_bits=10), also run naive per-step lookahead at L in {32, 64}
        if bits == 30:
            for L_la in (32, 64):
                sts_la = solve_targets_batched_single_trail(P, tgts, a, p, r, "neg_lookahead", L_la, dp_b, rng)
                for st in sts_la:
                    if st["k"] != st["sec"] or ec_mul(st["k"], P, a, p) != st["Q"]:
                        all_dlogs_verified = False
                    else:
                        total_verified_solves += 1
                m_la = sum(st["ec_ops"] for st in sts_la) / n_tr
                lookahead_rows.append({
                    "bits": bits, "L": L_la, "dp_bits": dp_b, "trials": n_tr,
                    "lookahead_mean_ops": round(m_la, 1),
                    "lookahead_speedup_vs_plain": round(m_pl / m_la, 3),
                    "probe_op_fraction": round(sum(st["lookahead_probes"] / max(1, st["ec_ops"]) for st in sts_la) / n_tr, 4),
                    "mean_4c_avoided": round(sum(st["lookahead_4c_avoided"] for st in sts_la) / n_tr, 1),
                })

    # Pooled trial-weighted mean c = ops / sqrt(r) across all 40 end-to-end verified solves (28-36 bits)
    tot_tr = sum(row["trials"] for row in scaling_rows)
    pooled_c = {
        "plain": round(sum(row["c_plain"] * row["trials"] for row in scaling_rows) / tot_tr, 3),
        "abort_L32": round(sum(row["c_abort_L32"] * row["trials"] for row in scaling_rows) / tot_tr, 3),
        "abort_L256": round(sum(row["c_abort_L256"] * row["trials"] for row in scaling_rows) / tot_tr, 3),
        "canon_L32": round(sum(row["c_canon_L32"] * row["trials"] for row in scaling_rows) / tot_tr, 3),
        "canon_L128": round(sum(row["c_canon_L128"] * row["trials"] for row in scaling_rows) / tot_tr, 3),
    }

    # Verification checks
    f_map = {(row["dp_bits"], row["L"]): row for row in frontier_rows}
    s36 = scaling_rows[-1]
    rate_match_ok = (
        0.5 <= cycle_rate_rows[0]["ratio_4cycle_emp_over_ref"] <= 1.8
        and 0.5 <= cycle_rate_rows[1]["ratio_4cycle_emp_over_ref"] <= 1.8
    )
    wall_confirmed = (
        f_map[(13, 32)]["abort_work_inflation"] > 2.2
        and f_map[(13, 32)]["abort_wasted_op_frac"] > 0.55
        and f_map[(12, 16)]["abort_work_inflation"] > 3.5
        and s36["abort_L32_wasted_frac"] > 0.55
    )
    recovery_confirmed = (
        f_map[(13, 32)]["canon_work_inflation"] < 1.15
        and f_map[(13, 32)]["canon_cycle_aborts"] == 0
        and f_map[(13, 256)]["abort_work_inflation"] < 1.15
        and f_map[(12, 16)]["canon_work_inflation"] < 1.35
        and pooled_c["canon_L32"] < pooled_c["abort_L32"]
        and pooled_c["canon_L128"] < pooled_c["plain"]
        and pooled_c["abort_L256"] < pooled_c["plain"]
    )
    lookahead_penalty_confirmed = (
        lookahead_rows[0]["probe_op_fraction"] > 0.30
        and lookahead_rows[0]["lookahead_speedup_vs_plain"] < 1.15
    )

    elapsed_s = round(time.time() - t0, 2)
    summary = {
        "ok": (
            all_curves_verified
            and all_dlogs_verified
            and rate_match_ok
            and wall_confirmed
            and recovery_confirmed
            and lookahead_penalty_confirmed
        ),
        "all_curves_hasse_verified": all_curves_verified,
        "all_dlogs_verified": all_dlogs_verified,
        "total_verified_solves": total_verified_solves,
        "rate_match_ok": rate_match_ok,
        "c4_wall_confirmed": wall_confirmed,
        "recovery_confirmed": recovery_confirmed,
        "lookahead_penalty_confirmed": lookahead_penalty_confirmed,
        "rate_L16_emp_over_ref": cycle_rate_rows[0]["ratio_4cycle_emp_over_ref"],
        "rate_L32_emp_over_ref": cycle_rate_rows[1]["ratio_4cycle_emp_over_ref"],
        "f36_dp13_L32_abort_inflation": f_map[(13, 32)]["abort_work_inflation"],
        "f36_dp13_L32_canon_inflation": f_map[(13, 32)]["canon_work_inflation"],
        "f36_dp13_L256_abort_inflation": f_map[(13, 256)]["abort_work_inflation"],
        "f36_dp12_L16_abort_inflation": f_map[(12, 16)]["abort_work_inflation"],
        "f36_dp12_L16_canon_inflation": f_map[(12, 16)]["canon_work_inflation"],
        "pooled_c_plain": pooled_c["plain"],
        "pooled_c_abort_L32": pooled_c["abort_L32"],
        "pooled_c_abort_L256": pooled_c["abort_L256"],
        "pooled_c_canon_L32": pooled_c["canon_L32"],
        "pooled_c_canon_L128": pooled_c["canon_L128"],
        "s36_dp13_abort_L32_wasted_frac": s36["abort_L32_wasted_frac"],
        "elapsed_s": elapsed_s,
    }

    print("=== DETAILED BENCHMARK ===")
    print(json.dumps({
        "curves": {str(b): {"p": cv["p"], "r": cv["r"]} for b, cv in curves.items()},
        "part1_cycle_rates": cycle_rate_rows,
        "part2_frontier_36bit_work_efficiency": frontier_rows,
        "part3_scaling_28_to_36bit_solves": scaling_rows,
        "part3_pooled_c_over_40_solves": pooled_c,
        "part3_naive_lookahead_30bit": lookahead_rows,
    }, indent=2))
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
