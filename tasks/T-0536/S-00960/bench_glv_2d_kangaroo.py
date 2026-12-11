#!/usr/bin/env python3
"""
Exact A_2 2D GLV-box kangaroo vs 1D kangaroo constant-factor analysis and
calibration on verified pseudo-Mersenne j = 0 prime-order elliptic curves.

Target family:
  E / F_p : y^2 = x^3 + b  (a = 0, j(E) = 0)
  p = 2^k - c = 1 (mod 3)  (pseudo-Mersenne prime, small sparse c)
  #E(F_p) = r              (prime order, cofactor h = 1, r != p)
  phi(x, y) = (beta*x, y)  (beta^2 + beta + 1 = 0 mod p, phi(P) = [lambda]P)

Benchmarks four restricted-space kangaroo algorithms across k in {20, 24, 28}
and W in {2^14, 2^16, 2^18, 2^20} (100 solves per algorithm per cell), plus a
full-range G_6-quotient Pollard rho baseline at k = 20:
  1. 1d_kangaroo:   Alternating 2-kangaroo Pollard/vOW on [0, W-1] (heur c = 2.0000)
  2. 2d_box_plain:  2D Gaudry-Schost on centered square [-H,H]^2   (heur c = 2.4328)
  3. 2d_box_neg:    2D Gaudry-Schost on [-H,H]^2 with +-1 symmetry (heur c = 1.7203)
  4. 2d_disk_g6:    2D Gaudry-Schost on G_6-invariant Eisenstein disk
                    B_R = {u^2 - u*v + v^2 <= R^2} with full G_6 = <-1, phi>
                    symmetry (heur c = 0.9649)

Verifies [n]P = Q and n == n_true on 100% of solves. Pure Python stdlib only.
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from typing import Dict, List, Optional, Tuple

# Verified pseudo-Mersenne j = 0 prime-order curves (y^2 = x^3 + b over F_p)
CURVES = {
    20: {
        "k": 20,
        "c": 3,
        "p": 1048573,
        "b": 2,
        "r": 1049791,
        "beta": 890900,
        "lam": 806936,
        "P": (1, 1047549),
    },
    24: {
        "k": 24,
        "c": 3,
        "p": 16777213,
        "b": 7,
        "r": 16770451,
        "beta": 5097910,
        "lam": 14401602,
        "P": (6, 8949508),
    },
    28: {
        "k": 28,
        "c": 309,
        "p": 268435147,
        "b": 3,
        "r": 268402669,
        "beta": 206117926,
        "lam": 263691965,
        "P": (1, 268435145),
    },
}

MASK64 = 0xFFFFFFFFFFFFFFFF


def is_prime(n: int) -> bool:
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
    for a in (2, 3, 5, 7, 11, 13, 17):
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
        lam = ((3 * x1 * x1) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (p - P[1]) % p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def verify_j0_curve(c: dict) -> dict:
    p, b, r, beta, lam, P = c["p"], c["b"], c["r"], c["beta"], c["lam"], c["P"]
    assert p == (1 << c["k"]) - c["c"]
    assert p % 3 == 1 and is_prime(p)
    assert is_prime(r) and r != p and r % 6 == 1
    assert abs(p + 1 - r) < 2 * math.isqrt(p) and r > 4 * math.isqrt(p) + 2
    assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
    assert ec_mul(r, P, p) is None
    assert beta != 1 and (beta * beta + beta + 1) % p == 0
    assert lam != 1 and (lam * lam + lam + 1) % r == 0
    phiP = ((beta * P[0]) % p, P[1])
    assert ec_mul(lam, P, p) == phiP
    return {
        "k": c["k"],
        "c": c["c"],
        "p": p,
        "b": b,
        "r": r,
        "beta": beta,
        "lam": lam,
        "sqrt_r": round(math.sqrt(r), 4),
    }


def compute_heuristic_constants() -> dict:
    """Compute exact closed-form / high-precision quadrature heuristic constants."""
    c_1d = 2.0
    # Plain 2D square box [-L/2, L/2]^2: sqrt(pi) * (4 - 2*sqrt(2))^2
    c_2d_box_plain = math.sqrt(math.pi) * (4.0 - 2.0 * math.sqrt(2.0)) ** 2
    c_2d_box_neg = c_2d_box_plain / math.sqrt(2.0)

    # 2D Eisenstein disk B_R: numerical integration of 2*rho / sqrt(lens_area(rho)/pi)
    steps = 50000
    acc = 0.0
    for i in range(steps):
        rho = (i + 0.5) / steps
        frac = (2.0 / math.pi) * math.acos(rho / 2.0) - (rho / math.pi) * math.sqrt(1.0 - 0.25 * rho * rho)
        acc += (2.0 * rho / math.sqrt(frac)) / steps
    c_2d_disk_plain = math.sqrt(math.pi) * acc
    c_2d_disk_g6 = c_2d_disk_plain / math.sqrt(6.0)
    c_rho_g6 = math.sqrt(math.pi / 12.0)

    return {
        "c_1d_heur": round(c_1d, 4),
        "c_2d_box_plain_heur": round(c_2d_box_plain, 4),
        "c_2d_box_neg_heur": round(c_2d_box_neg, 4),
        "c_2d_disk_plain_heur": round(c_2d_disk_plain, 4),
        "c_2d_disk_g6_heur": round(c_2d_disk_g6, 4),
        "c_rho_g6_heur": round(c_rho_g6, 4),
        "ratio_2d_box_neg_to_1d": round(c_2d_box_neg / c_1d, 4),
        "ratio_2d_disk_g6_to_1d": round(c_2d_disk_g6 / c_1d, 4),
        "breakeven_W_over_r_1d": round((c_rho_g6 / c_1d) ** 2, 4),
        "breakeven_W_over_r_2d_box_neg": round((c_rho_g6 / c_2d_box_neg) ** 2, 4),
        "breakeven_W_over_r_2d_disk_g6": round((c_rho_g6 / c_2d_disk_g6) ** 2, 4),
    }


def splitmix(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    return (z ^ (z >> 27)) & MASK64


def ec_add_fast(x1: int, y1: int, x2: int, y2: int, p: int):
    dx = x2 - x1
    if dx:
        lam = ((y2 - y1) * pow(dx, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        return x3, (lam * (x1 - x3) - y1) % p
    if (y1 + y2) % p == 0:
        return None
    lam = ((3 * x1 * x1) * pow(2 * y1, -1, p)) % p
    x3 = (lam * lam - 2 * x1) % p
    return x3, (lam * (x1 - x3) - y1) % p


def solve_1d_kangaroo(curve: dict, W: int, n_true: int, rng: random.Random) -> Tuple[int, bool]:
    """Alternating 2-kangaroo Pollard/vOW on [0, W-1] with mean jump ~ sqrt(W)/2."""
    p, r, P = curve["p"], curve["r"], curve["P"]
    Q = ec_mul(n_true, P, p)
    sw = math.sqrt(W)
    s = 32
    # Deterministic jump table with mean exactly ~ sqrt(W)/2
    # Spread uniformly over [1, round(sqrt(W))]
    max_j = max(2, int(round(sw)))
    jumps_d = [max(1, int(round((j + 0.5) * max_j / s))) for j in range(s)]
    # Small deterministic jitter to break arithmetic progressions while preserving mean
    for j in range(0, s, 2):
        delta = rng.randint(0, max(1, max_j // (2 * s)))
        if jumps_d[j] + delta <= max_j and j + 1 < s and jumps_d[j + 1] - delta >= 1:
            jumps_d[j] += delta
            jumps_d[j + 1] -= delta
    jumps_pt = [ec_mul(d, P, p) for d in jumps_d]

    t_pos = W // 2
    t_pt = ec_mul(t_pos, P, p)
    w_pos = 0
    w_pt = Q

    t_seen = {}
    w_seen = {}
    ops = 0

    def key_full(pt):
        return -1 if pt is None else ((pt[0] << 1) | (pt[1] & 1))

    kt = key_full(t_pt)
    kw = key_full(w_pt)
    if kt == kw:
        n_rec = (t_pos - w_pos) % r
        return 0, (n_rec == n_true and ec_mul(n_rec, P, p) == Q)
    t_seen[kt] = t_pos
    w_seen[kw] = w_pos

    while True:
        # Tame step
        jt = splitmix(kt) & 31
        t_pos += jumps_d[jt]
        if t_pt is None:
            t_pt = jumps_pt[jt]
        else:
            t_pt = ec_add_fast(t_pt[0], t_pt[1], jumps_pt[jt][0], jumps_pt[jt][1], p)
        ops += 1
        kt = key_full(t_pt)
        if kt in w_seen:
            n_rec = (t_pos - w_seen[kt]) % r
            return ops, (n_rec == n_true and ec_mul(n_rec, P, p) == Q)
        t_seen[kt] = t_pos

        # Wild step
        jw = splitmix(kw) & 31
        w_pos += jumps_d[jw]
        if w_pt is None:
            w_pt = jumps_pt[jw]
        else:
            w_pt = ec_add_fast(w_pt[0], w_pt[1], jumps_pt[jw][0], jumps_pt[jw][1], p)
        ops += 1
        kw = key_full(w_pt)
        if kw in t_seen:
            n_rec = (t_seen[kw] - w_pos) % r
            return ops, (n_rec == n_true and ec_mul(n_rec, P, p) == Q)
        w_seen[kw] = w_pos


def build_2d_jumps(curve: dict, max_coord: int, rng: random.Random, is_disk: bool, R2: int):
    """Build 32 jump vectors (da, db) and precomputed EC points J_j = [da]P + [db]phi(P)."""
    p, r, lam, P = curve["p"], curve["r"], curve["lam"], curve["P"]
    s = 32
    jumps = []
    # Mix medium and larger jumps (up to ~0.7*max_coord) for rapid uniform mixing inside region
    while len(jumps) < s:
        da = rng.randint(-max_coord, max_coord)
        db = rng.randint(-max_coord, max_coord)
        if da == 0 and db == 0:
            continue
        if is_disk and (da * da - da * db + db * db) > R2:
            continue
        sc = (da + db * lam) % r
        if sc == 0:
            continue
        pt = ec_mul(sc, P, p)
        jumps.append((da, db, pt[0], pt[1], (p - pt[1]) % p))
    return jumps


def solve_2d_kangaroo(
    curve: dict,
    W: int,
    mode: str,
    rng: random.Random,
) -> Tuple[int, int, bool]:
    """Run 2D Gaudry-Schost kangaroo in mode in {'box_plain', 'box_neg', 'disk_g6'}.

    Returns (walk_ops, actual_region_size, verified_exact).
    """
    p, r, beta, lam, P = curve["p"], curve["r"], curve["beta"], curve["lam"], curve["P"]
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r

    is_disk = mode == "disk_g6"
    if not is_disk:
        # Centered square [-H, H]^2 of exact cardinality (2H+1)^2 ~ W
        H = max(4, (int(round(math.sqrt(W))) - 1) // 2)
        actual_W = (2 * H + 1) ** 2
        R2 = 0
        # Sample target (n1, n2) uniformly in [-H, H]^2
        n1 = rng.randint(-H, H)
        n2 = rng.randint(-H, H)
        max_step = max(2, int(round(0.75 * H)))
        jumps = build_2d_jumps(curve, max_step, rng, False, 0)
        # Random starts inside [-H, H]^2
        ta, tb = rng.randint(-H, H), rng.randint(-H, H)
        wa, wb = rng.randint(-H, H), rng.randint(-H, H)
    else:
        # G_6-invariant Eisenstein disk B_R = {u^2 - u*v + v^2 <= R^2} of cardinality ~ W
        R2 = max(12, int(round((math.sqrt(3.0) / (2.0 * math.pi)) * W)))
        R_int = math.isqrt(R2) + 1
        # Exact cardinality of B_R via fast row counting (only depends on W; O(sqrt(W)))
        # For each v in [-max_v, max_v], u satisfies (u - v/2)^2 <= R^2 - 3v^2/4
        max_v = int(math.floor(math.sqrt(4.0 * R2 / 3.0)))
        actual_W = 0
        for v in range(-max_v, max_v + 1):
            disc = 4 * R2 - 3 * v * v
            if disc >= 0:
                sd = math.isqrt(disc)
                # u in [(v - sd)/2, (v + sd)/2] -> ceil((v-sd)/2) .. floor((v+sd)/2)
                u_lo = (v - sd + 1) // 2
                u_hi = (v + sd) // 2
                actual_W += max(0, u_hi - u_lo + 1)

        def sample_disk():
            lim = max_v + 1
            while True:
                u = rng.randint(-lim, lim)
                v = rng.randint(-lim, lim)
                if u * u - u * v + v * v <= R2:
                    return u, v

        n1, n2 = sample_disk()
        max_step = max(2, int(round(0.75 * R_int)))
        jumps = build_2d_jumps(curve, max_step, rng, True, max(4, int(round(0.55 * R2))))
        ta, tb = sample_disk()
        wa, wb = sample_disk()

    n_true = (n1 + n2 * lam) % r
    Q = ec_mul(n_true, P, p)

    t_pt = ec_mul((ta + tb * lam) % r, P, p)
    w_pt = ec_mul((n_true + wa + wb * lam) % r, P, p)

    def orbit_key(pt):
        if pt is None:
            return -1
        x, y = pt
        if mode == "box_plain":
            return (x << 1) | (y & 1)
        if mode == "box_neg":
            return x
        # disk_g6: exact G_6-invariant coordinate x^3 mod p
        return (x * x % p) * x % p

    def resolve_collision(t_entry, w_entry):
        a_t, b_t, pt_t = t_entry
        a_w, b_w, pt_w = w_entry
        if pt_t is None and pt_w is None:
            n_rec = ((a_t - a_w) + (b_t - b_w) * lam) % r
            return n_rec
        if pt_t is None or pt_w is None:
            return None
        xt, yt = pt_t
        xw, yw = pt_w
        st_val = (a_t + b_t * lam) % r
        sw_val = (a_w + b_w * lam) % r
        if mode == "box_plain":
            n_rec = (st_val - sw_val) % r
            return n_rec
        if mode == "box_neg":
            sgn = 1 if yt == yw else -1
            return (sgn * st_val - sw_val) % r
        # disk_g6: resolve m in {0,1,2} and sgn in {+1,-1} such that pt_w = sgn * phi^m(pt_t)
        if xw == xt:
            m_lam = 1
        elif xw == (beta * xt) % p:
            m_lam = lam
        else:
            m_lam = lam2
        sgn = 1 if yw == yt else -1
        return (sgn * m_lam * st_val - sw_val) % r

    t_seen = {}
    w_seen = {}

    kt = orbit_key(t_pt)
    kw = orbit_key(w_pt)
    if kt == kw:
        n_rec = resolve_collision((ta, tb, t_pt), (wa, wb, w_pt))
        ok = (n_rec == n_true) and (ec_mul(n_rec, P, p) == Q)
        return 0, actual_W, ok

    t_seen[kt] = (ta, tb, t_pt)
    w_seen[kw] = (wa, wb, w_pt)

    ops = 0
    step_idx = 0
    salt_t = rng.getrandbits(64)
    salt_w = rng.getrandbits(64)

    while True:
        step_idx += 1
        # Tame step (1 EC add, strictly inside region)
        h_t = splitmix(kt ^ salt_t ^ (step_idx * 0x9E3779B9))
        base_j = h_t & 31
        pref_sgn = 1 if (h_t & 32) else -1
        chosen = None
        for off in range(32):
            da, db, jx, jy, jny = jumps[(base_j + off) & 31]
            for sgn in (pref_sgn, -pref_sgn):
                na = ta + sgn * da
                nb = tb + sgn * db
                if not is_disk:
                    if -H <= na <= H and -H <= nb <= H:
                        chosen = (na, nb, jx, jy if sgn == 1 else jny)
                        break
                else:
                    if na * na - na * nb + nb * nb <= R2:
                        chosen = (na, nb, jx, jy if sgn == 1 else jny)
                        break
            if chosen is not None:
                break
        ta, tb, jx, jy = chosen
        if t_pt is None:
            t_pt = (jx, jy)
        else:
            t_pt = ec_add_fast(t_pt[0], t_pt[1], jx, jy, p)
        ops += 1
        kt = orbit_key(t_pt)
        if kt in w_seen:
            n_rec = resolve_collision((ta, tb, t_pt), w_seen[kt])
            ok = (n_rec == n_true) and (ec_mul(n_rec, P, p) == Q)
            return ops, actual_W, ok
        t_seen[kt] = (ta, tb, t_pt)

        # Wild step (1 EC add, strictly inside region)
        h_w = splitmix(kw ^ salt_w ^ (step_idx * 0xBF58476D))
        base_j = h_w & 31
        pref_sgn = 1 if (h_w & 32) else -1
        chosen = None
        for off in range(32):
            da, db, jx, jy, jny = jumps[(base_j + off) & 31]
            for sgn in (pref_sgn, -pref_sgn):
                na = wa + sgn * da
                nb = wb + sgn * db
                if not is_disk:
                    if -H <= na <= H and -H <= nb <= H:
                        chosen = (na, nb, jx, jy if sgn == 1 else jny)
                        break
                else:
                    if na * na - na * nb + nb * nb <= R2:
                        chosen = (na, nb, jx, jy if sgn == 1 else jny)
                        break
            if chosen is not None:
                break
        wa, wb, jx, jy = chosen
        if w_pt is None:
            w_pt = (jx, jy)
        else:
            w_pt = ec_add_fast(w_pt[0], w_pt[1], jx, jy, p)
        ops += 1
        kw = orbit_key(w_pt)
        if kw in t_seen:
            n_rec = resolve_collision(t_seen[kw], (wa, wb, w_pt))
            ok = (n_rec == n_true) and (ec_mul(n_rec, P, p) == Q)
            return ops, actual_W, ok
        w_seen[kw] = (wa, wb, w_pt)


def solve_g6_pollard_rho(curve: dict, n_true: int, rng: random.Random) -> Tuple[int, int, bool]:
    """Full-range G_6-quotient Pollard rho with lookahead/escape fruitless-cycle handling."""
    p, r, beta, lam, P = curve["p"], curve["r"], curve["beta"], curve["lam"], curve["P"]
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    Q = ec_mul(n_true, P, p)

    s = 20
    u_arr = [rng.randrange(1, r) for _ in range(s)]
    v_arr = [rng.randrange(1, r) for _ in range(s)]
    m_pts = []
    for u, v in zip(u_arr, v_arr):
        e = (u + v * n_true) % r
        while e == 0:
            u = (u + 1) % r
            e = (u + v * n_true) % r
        m_pts.append(ec_mul(e, P, p))

    def canon_g6(pt, ca, cb):
        if pt is None:
            return None, ca, cb
        x, y = pt
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        if x <= x1 and x <= x2:
            cx, m_lam = x, 1
        elif x1 <= x and x1 <= x2:
            cx, m_lam = x1, lam
        else:
            cx, m_lam = x2, lam2
        ny = p - y
        if ny < y:
            cy, sgn = ny, -1
        else:
            cy, sgn = y, 1
        mult = (sgn * m_lam) % r
        return (cx, cy), (ca * mult) % r, (cb * mult) % r

    seen = {}
    a0 = rng.randrange(1, r)
    b0 = rng.randrange(1, r)
    cur = ec_mul((a0 + b0 * n_true) % r, P, p)
    cur, ca, cb = canon_g6(cur, a0, b0)
    ops = 0
    escapes = 0

    while True:
        key = -1 if cur is None else cur[0]
        prev = seen.get(key)
        if prev is not None:
            pa, pb = prev
            db = (cb - pb) % r
            if db != 0:
                n_rec = ((pa - ca) * pow(db, -1, r)) % r
                return ops, escapes, (n_rec == n_true and ec_mul(n_rec, P, p) == Q)
            # Fruitless cycle: escape via deterministic fresh jump
            escapes += 1
            j = (splitmix(key ^ (escapes * 0x9E3779B9)) % s)
            ca = (ca + u_arr[j]) % r
            cb = (cb + v_arr[j]) % r
            mx, my = m_pts[j]
            cur = (mx, my) if cur is None else ec_add_fast(cur[0], cur[1], mx, my, p)
            cur, ca, cb = canon_g6(cur, ca, cb)
            ops += 1
            continue
        seen[key] = (ca, cb)

        j = splitmix(key) % s
        ca = (ca + u_arr[j]) % r
        cb = (cb + v_arr[j]) % r
        mx, my = m_pts[j]
        cur = (mx, my) if cur is None else ec_add_fast(cur[0], cur[1], mx, my, p)
        cur, ca, cb = canon_g6(cur, ca, cb)
        ops += 1


def stats_summary(ops_list: List[int], norm: float, verified: int, c_heur: float) -> dict:
    n = len(ops_list)
    ratios = [o / norm for o in ops_list]
    mean_r = sum(ratios) / n
    var_r = sum((x - mean_r) ** 2 for x in ratios) / (n - 1) if n > 1 else 0.0
    se_r = math.sqrt(var_r / n)
    return {
        "trials": n,
        "verified": verified,
        "mean_ops": round(sum(ops_list) / n, 2),
        "mean_c": round(mean_r, 4),
        "se_c": round(se_r, 4),
        "c_heur": round(c_heur, 4),
        "gap_emp_minus_heur": round(mean_r - c_heur, 4),
    }


def main():
    t0 = time.perf_counter()
    verified_curves = {str(k): verify_j0_curve(c) for k, c in CURVES.items()}
    heur = compute_heuristic_constants()

    # Scale-model matrix spanning k in {20, 24, 28} and W in {2^14, 2^16, 2^18, 2^20}
    # Every cell satisfies W <= r / 16 so restricted interval is well inside Z/rZ.
    plan = [
        (20, 14, 100),
        (20, 16, 100),
        (24, 14, 100),
        (24, 16, 100),
        (24, 18, 100),
        (24, 20, 100),
        (28, 16, 100),
        (28, 18, 100),
        (28, 20, 100),
    ]

    cells = []
    agg_ratios = {
        "1d_kangaroo": [],
        "2d_box_plain": [],
        "2d_box_neg": [],
        "2d_disk_g6": [],
    }
    total_solves = 0
    total_verified = 0

    for idx, (k_bits, w_bits, n_trials) in enumerate(plan):
        curve = CURVES[k_bits]
        W = 1 << w_bits
        rng = random.Random(53600 + idx * 101)

        # 1. 1D alternating kangaroo
        ops_1d, ver_1d = [], 0
        for _ in range(n_trials):
            n_true = rng.randrange(0, W)
            o, ok = solve_1d_kangaroo(curve, W, n_true, rng)
            ops_1d.append(o)
            ver_1d += int(ok)
        st_1d = stats_summary(ops_1d, math.sqrt(W), ver_1d, heur["c_1d_heur"])
        agg_ratios["1d_kangaroo"].extend([o / math.sqrt(W) for o in ops_1d])

        # 2. 2D box plain
        ops_bp, ver_bp, act_W_bp = [], 0, W
        for _ in range(n_trials):
            o, act_W_bp, ok = solve_2d_kangaroo(curve, W, "box_plain", rng)
            ops_bp.append(o)
            ver_bp += int(ok)
        st_bp = stats_summary(ops_bp, math.sqrt(act_W_bp), ver_bp, heur["c_2d_box_plain_heur"])
        agg_ratios["2d_box_plain"].extend([o / math.sqrt(act_W_bp) for o in ops_bp])

        # 3. 2D box negation (+-1)
        ops_bn, ver_bn, act_W_bn = [], 0, W
        for _ in range(n_trials):
            o, act_W_bn, ok = solve_2d_kangaroo(curve, W, "box_neg", rng)
            ops_bn.append(o)
            ver_bn += int(ok)
        st_bn = stats_summary(ops_bn, math.sqrt(act_W_bn), ver_bn, heur["c_2d_box_neg_heur"])
        agg_ratios["2d_box_neg"].extend([o / math.sqrt(act_W_bn) for o in ops_bn])

        # 4. 2D Eisenstein disk with full G_6 = <-1, phi> symmetry
        ops_g6, ver_g6, act_W_g6 = [], 0, W
        for _ in range(n_trials):
            o, act_W_g6, ok = solve_2d_kangaroo(curve, W, "disk_g6", rng)
            ops_g6.append(o)
            ver_g6 += int(ok)
        st_g6 = stats_summary(ops_g6, math.sqrt(act_W_g6), ver_g6, heur["c_2d_disk_g6_heur"])
        agg_ratios["2d_disk_g6"].extend([o / math.sqrt(act_W_g6) for o in ops_g6])

        total_solves += 4 * n_trials
        total_verified += ver_1d + ver_bp + ver_bn + ver_g6

        cells.append({
            "k": k_bits,
            "W_bits": w_bits,
            "W": W,
            "actual_W_box": act_W_bp,
            "actual_W_disk": act_W_g6,
            "1d_kangaroo": st_1d,
            "2d_box_plain": st_bp,
            "2d_box_neg": st_bn,
            "2d_disk_g6": st_g6,
            "emp_ratio_box_neg_to_1d": round(st_bn["mean_c"] / st_1d["mean_c"], 4),
            "emp_ratio_disk_g6_to_1d": round(st_g6["mean_c"] / st_1d["mean_c"], 4),
        })

    # Full-range G_6 Pollard rho calibration on k = 20 (100 independent solves)
    rng_rho = random.Random(53699)
    c20 = CURVES[20]
    rho_ops, rho_esc, rho_ver = [], 0, 0
    for _ in range(100):
        n_true = rng_rho.randrange(2, c20["r"] - 1)
        o, esc, ok = solve_g6_pollard_rho(c20, n_true, rng_rho)
        rho_ops.append(o)
        rho_esc += esc
        rho_ver += int(ok)
    total_solves += 100
    total_verified += rho_ver
    rho_stats = stats_summary(rho_ops, math.sqrt(c20["r"]), rho_ver, heur["c_rho_g6_heur"])
    rho_stats["total_fruitless_escapes"] = rho_esc

    # Pooled estimates across all 900 solves per kangaroo algorithm
    def pool(vals: List[float]):
        m = sum(vals) / len(vals)
        v = sum((x - m) ** 2 for x in vals) / (len(vals) - 1)
        return round(m, 4), round(math.sqrt(v / len(vals)), 4)

    m_1d, se_1d = pool(agg_ratios["1d_kangaroo"])
    m_bp, se_bp = pool(agg_ratios["2d_box_plain"])
    m_bn, se_bn = pool(agg_ratios["2d_box_neg"])
    m_g6, se_g6 = pool(agg_ratios["2d_disk_g6"])

    # OLS log-log slope of mean_ops vs W across W in {2^14, 2^16, 2^18, 2^20} on k=24
    k24_cells = [c for c in cells if c["k"] == 24]
    xs = [math.log2(c["W"]) for c in k24_cells]
    mx = sum(xs) / len(xs)

    def ols_slope(ys):
        my = sum(ys) / len(ys)
        num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        den = sum((x - mx) ** 2 for x in xs)
        return round(num / den, 4)

    slopes_k24 = {
        "1d_kangaroo": ols_slope([math.log2(c["1d_kangaroo"]["mean_ops"]) for c in k24_cells]),
        "2d_box_plain": ols_slope([math.log2(c["2d_box_plain"]["mean_ops"]) for c in k24_cells]),
        "2d_box_neg": ols_slope([math.log2(c["2d_box_neg"]["mean_ops"]) for c in k24_cells]),
        "2d_disk_g6": ols_slope([math.log2(c["2d_disk_g6"]["mean_ops"]) for c in k24_cells]),
    }

    elapsed = round(time.perf_counter() - t0, 3)

    summary = {
        "ok": True,
        "elapsed_sec": elapsed,
        "curves_verified": len(verified_curves),
        "total_solves": total_solves,
        "total_verified": total_verified,
        "pooled_c_1d": m_1d,
        "pooled_se_1d": se_1d,
        "pooled_c_2d_box_plain": m_bp,
        "pooled_se_2d_box_plain": se_bp,
        "pooled_c_2d_box_neg": m_bn,
        "pooled_se_2d_box_neg": se_bn,
        "pooled_c_2d_disk_g6": m_g6,
        "pooled_se_2d_disk_g6": se_g6,
        "pooled_ratio_box_neg_to_1d": round(m_bn / m_1d, 4),
        "pooled_ratio_disk_g6_to_1d": round(m_g6 / m_1d, 4),
        "fullrange_g6_rho_c": rho_stats["mean_c"],
        "fullrange_g6_rho_se": rho_stats["se_c"],
        "k24_slope_1d": slopes_k24["1d_kangaroo"],
        "k24_slope_2d_disk_g6": slopes_k24["2d_disk_g6"],
        "full_range_o_sqrt_r_improvement": False,
    }

    if "--full" in sys.argv:
        print(json.dumps({
            "summary": summary,
            "heuristic_constants": heur,
            "curves": verified_curves,
            "cells": cells,
            "fullrange_g6_rho_k20": rho_stats,
            "k24_log2_slopes": slopes_k24,
        }, indent=2))
    else:
        repro = {k: v for k, v in summary.items() if k != "elapsed_sec"}
        print(json.dumps(repro, sort_keys=True))


if __name__ == "__main__":
    main()
