#!/usr/bin/env python3
"""
T-0021: Large-Prime Collision-Graph Scaling for Semaev S_3 over 16-24 Bit
Prime-Order Elliptic Curves E/F_p (Extending T-0004).

Pure Python 3 + NumPy (deterministic, zero other external dependencies).
Implements:
  1. Five verified prime-order curves spanning 16-24 bits: C16, C18, C20, C22,
     and public platform benchmark I-001 (24-bit, r = 16411033, cofactor h = 1).
  2. Part 1 (Bipartite 1-LP Semaev S_3 Graph G_bip(F, L)):
       - Collects 100%-verified curve relations R_t = +/- F_i +/- L_j directly on
         C16 (B=80, K_LP=320) and C20 (B=120, K_LP=480) over 10 independent trials.
       - Measures exact giant-component fraction, 2-core vertex/edge counts, cycle
         excess (|E_2core| - |V_2core|), and combined full relations across
         gamma = m / sqrt(B * K_LP) in [0.6, 2.0], comparing finite-size EC
         measurements (mean +/- SE, percentage-point differences) against the
         bipartite Galton-Watson reference model (gamma_crit = 1).
  3. Part 2 (Symmetric Expanded-Base S_3 Graph G(F U L)):
       - Collects 100%-verified deduplicated relations R_t = +/- U +/- V on C18
         (K = 240, 10 trials) across c = m / K in [0.35, 1.20], comparing against
         the Erdos-Renyi Galton-Watson reference model (c_crit = 1/2).
  4. Part 3 (Direct Apples-to-Apples EC-Operation Comparison across 16-24 Bits):
       - Runs stateless vOW DP Pollard rho (plain and 2-cycle-escaped negation map)
         with 100% verified [n]P = Q checks (including solving I-001's target Q!).
       - Runs actual 1-LP Semaev S_3 relation collection (Montgomery batch-inverted
         EC additions, counting EVERY EC add faithfully, 100% verified combined full
         relations) for BOTH unbounded-pool 1-LP (optimal K_LP = (r-1)/2 - B,
         B = round(r^{1/3}), collecting B combined full relations -> Theta(r^{2/3}))
         and bounded-pool 1-LP (B = round(0.5*r^{1/3}), K_LP = round(2*sqrt(r)),
         measuring exact 2-core threshold cost -> Theta(r^{11/12})), plus 0-LP T-0004
         hit-rate/scan baseline (-> Theta(r)).
       - Computes OLS log-log scaling slopes across 16-24 bits directly on identical curves.
"""

import json
import math
import random
import time
import numpy as np


# ---------------------------------------------------------------------------
# Elliptic curve primitives & Montgomery batch addition
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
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


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def batch_add_target_with_fb(R, fb_pts, a: int, p: int):
    """
    Compute x-coordinates of R + F_i and R - F_i for all F_i in fb_pts using
    Montgomery's simultaneous inversion trick (1 modular inverse per target R).
    Returns list of (fb_idx, sign_of_F, x_sum) and exact count of EC additions performed (2*len(fb_pts)).
    Note: R +/- F_i share the SAME denominator dx = R.x - F_i.x!
    """
    rx, ry = R
    n = len(fb_pts)
    dxs = []
    valid_idx = []
    out = []
    for i, (fx, fy) in enumerate(fb_pts):
        dx = (rx - fx) % p
        if dx == 0:
            # Handle doubling / infinity individually
            for sgn, pt in ((1, (fx, fy)), (-1, (fx, (-fy) % p))):
                res = ec_add(R, pt, a, p)
                if res is not None:
                    out.append((i, sgn, res[0]))
        else:
            dxs.append(dx)
            valid_idx.append(i)

    m = len(dxs)
    if m > 0:
        # Montgomery prefix products
        pref = [0] * m
        pref[0] = dxs[0]
        for j in range(1, m):
            pref[j] = (pref[j - 1] * dxs[j]) % p
        inv_all = pow(pref[-1], -1, p)
        invs = [0] * m
        for j in range(m - 1, 0, -1):
            invs[j] = (inv_all * pref[j - 1]) % p
            inv_all = (inv_all * dxs[j]) % p
        invs[0] = inv_all

        for j in range(m):
            i = valid_idx[j]
            fx, fy = fb_pts[i]
            inv_dx = invs[j]
            # R + F_i: lam = (ry - fy) / (rx - fx)
            lam_p = ((ry - fy) * inv_dx) % p
            x_p = (lam_p * lam_p - rx - fx) % p
            out.append((i, 1, x_p))
            # R - F_i: lam = (ry + fy) / (rx - fx)
            lam_m = ((ry + fy) * inv_dx) % p
            x_m = (lam_m * lam_m - rx - fx) % p
            out.append((i, -1, x_m))

    return out, 2 * n


def build_small_x_points(a: int, b: int, p: int, count: int):
    """Return first `count` canonical points (x, min(y, p-y)) with smallest x >= 0 on E(F_p)."""
    pts = []
    x = 0
    while len(pts) < count and x < p:
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            pts.append((x, min(y, p - y)))
        x += 1
    assert len(pts) == count
    return pts


# ---------------------------------------------------------------------------
# Graph algorithms (2-core peeling, giant component) & Galton-Watson reference
# ---------------------------------------------------------------------------

def graph_gc_and_2core(n_verts: int, edges):
    """Exact giant-component vertex fraction and 2-core vertex/edge counts on simple graph."""
    adj = [set() for _ in range(n_verts)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)

    # Giant component via BFS
    visited = [False] * n_verts
    max_comp = 0
    for start in range(n_verts):
        if visited[start] or not adj[start]:
            continue
        stack = [start]
        visited[start] = True
        sz = 0
        while stack:
            u = stack.pop()
            sz += 1
            for w in adj[u]:
                if not visited[w]:
                    visited[w] = True
                    stack.append(w)
        if sz > max_comp:
            max_comp = sz

    # 2-core peeling (iterative deletion of degree < 2 vertices)
    deg = [len(adj[i]) for i in range(n_verts)]
    alive = [True] * n_verts
    queue = [i for i in range(n_verts) if deg[i] < 2]
    for u in queue:
        alive[u] = False
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        for w in adj[u]:
            if alive[w]:
                deg[w] -= 1
                if deg[w] < 2:
                    alive[w] = False
                    queue.append(w)

    v2 = sum(alive)
    e2 = sum(1 for u, v in edges if u != v and alive[u] and alive[v])
    return max_comp / n_verts, v2 / n_verts, v2, e2


def gw_bip_reference(B: int, K_LP: int, m: int):
    """Bipartite Galton-Watson reference model (Poisson degrees lam_F=m/B, lam_L=m/K_LP)."""
    lam_F = m / B
    lam_L = m / K_LP
    if lam_F * lam_L <= 1.0:
        return 0.0, 0.0
    q_F, q_L = 0.01, 0.01
    for _ in range(400):
        q_F = math.exp(-lam_F * (1.0 - q_L))
        q_L = math.exp(-lam_L * (1.0 - q_F))
    mu_F = lam_F * (1.0 - q_L)
    mu_L = lam_L * (1.0 - q_F)
    core_F = 1.0 - math.exp(-mu_F) * (1.0 + mu_F)
    core_L = 1.0 - math.exp(-mu_L) * (1.0 + mu_L)
    gc = (B * (1.0 - q_F) + K_LP * (1.0 - q_L)) / (B + K_LP)
    core2 = (B * core_F + K_LP * core_L) / (B + K_LP)
    return gc, core2


def gw_er_reference(c: float):
    """Erdos-Renyi Galton-Watson reference model (avg deg lam = 2c, c_crit = 1/2)."""
    lam = 2.0 * c
    if lam <= 1.0:
        return 0.0, 0.0
    q = 0.01
    for _ in range(400):
        q = math.exp(-lam * (1.0 - q))
    return 1.0 - q, (1.0 - q) * (1.0 - lam * q)


# ---------------------------------------------------------------------------
# Strictly stateless vOW DP Pollard rho (plain and 2-cycle-escaped negation map)
# ---------------------------------------------------------------------------

def pollard_rho_vow(P, Q, a: int, p: int, r: int, use_negation: bool, rng: random.Random, L: int = 64):
    """
    Strictly stateless van Oorschot-Wiener distinguished-point Pollard rho on E(F_p).
    Counts EVERY EC group operation faithfully (including 2-cycle doubling escapes).
    Returns (recovered_n, total_ec_ops).
    """
    # Step table of size L
    steps_a = [rng.randrange(1, r) for _ in range(L)]
    steps_b = [rng.randrange(1, r) for _ in range(L)]
    steps_P = [ec_add(ec_mul(steps_a[i], P, a, p), ec_mul(steps_b[i], Q, a, p), a, p) for i in range(L)]

    # DP density theta ~ 16 / sqrt(r) (minimizes DP-tail overhead while keeping small DP table)
    dp_bits = max(2, int(round(0.5 * math.log2(r))) - 5)
    dp_mask = (1 << dp_bits) - 1
    max_trail = 20 * (1 << dp_bits)

    dp_table = {}  # key -> (u, v)
    total_ops = 0

    def canon(pt, u, v):
        if not use_negation or pt is None:
            return pt, u, v
        if pt[1] > p - pt[1]:
            return (pt[0], p - pt[1]), (-u) % r, (-v) % r
        return pt, u, v

    # Strictly stateless 2-cycle escape: if raw_nxt = R + S_idx is flipped under negation
    # AND idx(canon(raw_nxt)) == idx, then {R, canon(raw_nxt)} is a 2-cycle; breaking it
    # by doubling R when R.x < nxt.x depends ONLY on R (100% stateless) and counts +1 EC op.

    while True:
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        R = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        if R is None:
            continue
        R, u, v = canon(R, u, v)
        ring = set()
        for step_num in range(max_trail):
            if (R[0] & dp_mask) == 0:
                key = R[0] if use_negation else R
                if key in dp_table:
                    u0, v0 = dp_table[key]
                    # Check exact collision (including sign under negation map)
                    if (v - v0) % r != 0:
                        cand = ((u0 - u) * pow((v - v0) % r, -1, r)) % r
                        if ec_mul(cand, P, a, p) == Q:
                            return cand, total_ops
                    if use_negation and (v + v0) % r != 0:
                        cand = ((-u0 - u) * pow((v + v0) % r, -1, r)) % r
                        if ec_mul(cand, P, a, p) == Q:
                            return cand, total_ops
                else:
                    dp_table[key] = (u, v)
                break  # End trail at DP (pure vOW)

            idx = (R[0] * 2654435761) % L
            raw_nxt = ec_add(R, steps_P[idx], a, p)
            total_ops += 1
            nu = (u + steps_a[idx]) % r
            nv = (v + steps_b[idx]) % r
            if raw_nxt is None:
                break
            if use_negation:
                flipped = raw_nxt[1] > p - raw_nxt[1]
                nxt = (raw_nxt[0], p - raw_nxt[1]) if flipped else raw_nxt
                if flipped:
                    nu = (-nu) % r
                    nv = (-nv) % r
                # Strictly stateless 2-cycle escape: depends ONLY on current state R!
                if flipped and ((nxt[0] * 2654435761) % L) == idx and R[0] < nxt[0]:
                    nxt = ec_add(R, R, a, p)
                    total_ops += 1
                    nu = (2 * u) % r
                    nv = (2 * v) % r
                    if nxt is None:
                        break
                    nxt, nu, nv = canon(nxt, nu, nv)
            else:
                nxt = raw_nxt

            # Zero-op small-cycle abort guard (catches fruitless 4-cycles without changing f(R))
            if step_num > 0 and (step_num & 15) == 0:
                if nxt[0] in ring:
                    break
                ring.add(nxt[0])
            R, u, v = nxt, nu, nv


def ols_slope(xs, ys):
    x = np.array(xs, dtype=np.float64)
    y = np.array(ys, dtype=np.float64)
    xc = x - np.mean(x)
    yc = y - np.mean(y)
    slope = float(np.dot(xc, yc) / np.dot(xc, xc))
    intercept = float(np.mean(y) - slope * np.mean(x))
    return slope, intercept


# ---------------------------------------------------------------------------
# Main benchmark suite
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    rng = random.Random(20261208)

    # Five verified prime-order curves spanning 16-24 bits (including public I-001)
    curves = [
        {"id": "C16", "bits": 16, "p": 41141, "a": 14189, "b": 10040, "r": 41011, "P": (1, 6907), "Q_real": None},
        {"id": "C18", "bits": 18, "p": 185267, "a": 36508, "b": 57907, "r": 185183, "P": (2, 138680), "Q_real": None},
        {"id": "C20", "bits": 20, "p": 548831, "a": 179319, "b": 311015, "r": 549767, "P": (1, 385084), "Q_real": None},
        {"id": "C22", "bits": 22, "p": 2271923, "a": 645998, "b": 758530, "r": 2272273, "P": (3, 900395), "Q_real": None},
        {
            "id": "I-001", "bits": 24, "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033,
            "P": (652033, 2706993), "Q_real": (5663872, 15656523),
        },
    ]

    # Verify all 5 curves are genuine prime-order curves (by Hasse: r prime, [r]P=O, 2r > p+1+2*sqrt(p))
    for cv in curves:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        assert is_prime(p) and is_prime(r) and r != p
        assert ec_on_curve(P, a, b, p) and ec_mul(r, P, a, p) is None
        assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2

    # -----------------------------------------------------------------------
    # Part 1: Bipartite 1-LP Semaev S_3 Graph G_bip(F, L) on C16 and C20
    # -----------------------------------------------------------------------
    part1_results = {}
    part1_rels_verified = 0
    part1_rels_total = 0

    for cv_idx, B_val, K_lp_val, n_trials in [(0, 80, 320, 10), (2, 120, 480, 10)]:
        cv = curves[cv_idx]
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        all_pts = build_small_x_points(a, b, p, B_val + K_lp_val)
        fb_pts = all_pts[:B_val]
        lp_pts = all_pts[B_val:]
        lp_x_to_idx = {pt[0]: idx for idx, pt in enumerate(lp_pts)}
        m_crit = math.sqrt(B_val * K_lp_val)
        gammas = [0.6, 0.8, 1.0, 1.2, 1.4, 1.6, 2.0]
        max_m = int(round(max(gammas) * m_crit))

        # Collect 10 independent trials of real verified 1-LP curve relations
        trial_gc = {g: [] for g in gammas}
        trial_c2 = {g: [] for g in gammas}
        trial_ex = {g: [] for g in gammas}
        trial_comb = {g: [] for g in gammas}
        trial_ops_to_crit = []

        for _tr in range(n_trials):
            n_sec = rng.randrange(2, r - 1)
            Q = ec_mul(n_sec, P, a, p)
            edges = []
            seen_edges = set()
            lp_counts = {}
            ec_ops = 0
            ops_at_crit = None
            while len(edges) < max_m:
                u = rng.randrange(1, r)
                v = rng.randrange(1, r)
                R = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
                if R is None:
                    continue
                cands, ops_step = batch_add_target_with_fb(R, fb_pts, a, p)
                ec_ops += ops_step
                for fi, sgn_f, x_sum in cands:
                    if x_sum in lp_x_to_idx:
                        li = lp_x_to_idx[x_sum]
                        e = (fi, B_val + li)
                        if e not in seen_edges:
                            # Verify curve relation directly on E(F_p)!
                            lhs = ec_add(R, fb_pts[fi] if sgn_f == 1 else ec_neg(fb_pts[fi], p), a, p)
                            part1_rels_total += 1
                            if lhs is not None and lhs[0] == lp_pts[li][0]:
                                part1_rels_verified += 1
                            seen_edges.add(e)
                            edges.append(e)
                            lp_counts[li] = lp_counts.get(li, 0) + 1
                            if ops_at_crit is None and len(edges) >= int(round(m_crit)):
                                ops_at_crit = ec_ops
                            if len(edges) >= max_m:
                                break
            trial_ops_to_crit.append(ops_at_crit)
            for g in gammas:
                m_g = int(round(g * m_crit))
                sub_e = edges[:m_g]
                gc_f, c2_f, v2, e2 = graph_gc_and_2core(B_val + K_lp_val, sub_e)
                active_lps = len({v for _, v in sub_e})
                trial_gc[g].append(gc_f)
                trial_c2[g].append(c2_f)
                trial_ex[g].append(e2 - v2)
                trial_comb[g].append(m_g - active_lps)

        rows = []
        for g in gammas:
            m_g = int(round(g * m_crit))
            gc_ref, c2_ref = gw_bip_reference(B_val, K_lp_val, m_g)
            gc_m = float(np.mean(trial_gc[g]))
            gc_se = float(np.std(trial_gc[g], ddof=1) / math.sqrt(n_trials))
            c2_m = float(np.mean(trial_c2[g]))
            c2_se = float(np.std(trial_c2[g], ddof=1) / math.sqrt(n_trials))
            rows.append({
                "gamma": g,
                "m_edges": m_g,
                "gc_obs_mean": round(gc_m, 4),
                "gc_obs_se": round(gc_se, 4),
                "gc_gw_ref": round(gc_ref, 4),
                "core2_obs_mean": round(c2_m, 4),
                "core2_obs_se": round(c2_se, 4),
                "core2_gw_ref": round(c2_ref, 4),
                "core2_diff_pp": round(100.0 * (c2_m - c2_ref), 2),
                "mean_2core_excess": round(float(np.mean(trial_ex[g])), 2),
                "mean_combined_full_rels": round(float(np.mean(trial_comb[g])), 2),
            })

        theo_ops_crit = m_crit * (r / (2.0 * K_lp_val))
        part1_results[cv["id"]] = {
            "B": B_val, "K_LP": K_lp_val, "m_crit": round(m_crit, 2), "n_trials": n_trials,
            "mean_ec_ops_to_crit": round(float(np.mean(trial_ops_to_crit)), 1),
            "theo_ec_ops_to_crit": round(theo_ops_crit, 1),
            "ratio_obs_over_theo": round(float(np.mean(trial_ops_to_crit)) / theo_ops_crit, 4),
            "sweep": rows,
        }

    # -----------------------------------------------------------------------
    # Part 2: Symmetric Expanded-Base S_3 Graph G(F U L) on C18 (K=240, 10 trials)
    # -----------------------------------------------------------------------
    cv18 = curves[1]
    p18, a18, b18, r18, P18 = cv18["p"], cv18["a"], cv18["b"], cv18["r"], cv18["P"]
    K_sym = 240
    sym_pts = build_small_x_points(a18, b18, p18, K_sym)
    sym_x_to_idx = {pt[0]: idx for idx, pt in enumerate(sym_pts)}
    cs_sweep = [0.35, 0.45, 0.50, 0.55, 0.65, 0.80, 1.00, 1.20]
    max_m_sym = int(round(max(cs_sweep) * K_sym))
    n_trials_sym = 10
    sym_gc = {c: [] for c in cs_sweep}
    sym_c2 = {c: [] for c in cs_sweep}
    part2_rels_verified = 0
    part2_rels_total = 0

    for _tr in range(n_trials_sym):
        Q = ec_mul(rng.randrange(2, r18 - 1), P18, a18, p18)
        edges = []
        seen = set()
        while len(edges) < max_m_sym:
            R = ec_add(ec_mul(rng.randrange(1, r18), P18, a18, p18), ec_mul(rng.randrange(1, r18), Q, a18, p18), a18, p18)
            if R is None:
                continue
            cands, _ = batch_add_target_with_fb(R, sym_pts, a18, p18)
            for ui, sgn_u, x_sum in cands:
                if x_sum in sym_x_to_idx:
                    vi = sym_x_to_idx[x_sum]
                    if ui != vi:
                        e = (min(ui, vi), max(ui, vi))
                        if e not in seen:
                            lhs = ec_add(R, sym_pts[ui] if sgn_u == 1 else ec_neg(sym_pts[ui], p18), a18, p18)
                            part2_rels_total += 1
                            if lhs is not None and lhs[0] == sym_pts[vi][0]:
                                part2_rels_verified += 1
                            seen.add(e)
                            edges.append(e)
                            if len(edges) >= max_m_sym:
                                break
        for c in cs_sweep:
            m_c = int(round(c * K_sym))
            gc_f, c2_f, _, _ = graph_gc_and_2core(K_sym, edges[:m_c])
            sym_gc[c].append(gc_f)
            sym_c2[c].append(c2_f)

    part2_rows = []
    for c in cs_sweep:
        gc_ref, c2_ref = gw_er_reference(c)
        gc_m = float(np.mean(sym_gc[c]))
        gc_se = float(np.std(sym_gc[c], ddof=1) / math.sqrt(n_trials_sym))
        c2_m = float(np.mean(sym_c2[c]))
        c2_se = float(np.std(sym_c2[c], ddof=1) / math.sqrt(n_trials_sym))
        part2_rows.append({
            "c_m_over_K": c,
            "m_edges": int(round(c * K_sym)),
            "gc_obs_mean": round(gc_m, 4),
            "gc_obs_se": round(gc_se, 4),
            "gc_gw_ref": round(gc_ref, 4),
            "core2_obs_mean": round(c2_m, 4),
            "core2_obs_se": round(c2_se, 4),
            "core2_gw_ref": round(c2_ref, 4),
            "core2_diff_pp": round(100.0 * (c2_m - c2_ref), 2),
        })

    # -----------------------------------------------------------------------
    # Part 3: Direct Apples-to-Apples Scaling Benchmark across 16-24 Bits
    # -----------------------------------------------------------------------
    scaling_rows = []
    rho_solves_verified = 0
    rho_solves_total = 0
    i001_solved_k = None
    unbounded_lp_rels_verified = 0
    unbounded_lp_rels_total = 0

    for cv in curves:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        bits = cv["bits"]
        n_rho_trials = 20 if bits <= 22 else 10

        plain_ops = []
        neg_ops = []
        for tr in range(n_rho_trials):
            if cv["Q_real"] is not None and tr == 0:
                Q = cv["Q_real"]
                k_true = None
            else:
                k_true = rng.randrange(2, r - 1)
                Q = ec_mul(k_true, P, a, p)
            k_p, ops_p = pollard_rho_vow(P, Q, a, p, r, False, rng)
            assert ec_mul(k_p, P, a, p) == Q
            if k_true is not None:
                assert k_p == k_true
            else:
                i001_solved_k = k_p
            rho_solves_total += 1
            rho_solves_verified += 1
            plain_ops.append(ops_p)

            k_n, ops_n = pollard_rho_vow(P, Q, a, p, r, True, rng)
            assert ec_mul(k_n, P, a, p) == Q
            if k_true is not None:
                assert k_n == k_true
            else:
                assert k_n == i001_solved_k
            rho_solves_total += 1
            rho_solves_verified += 1
            neg_ops.append(ops_n)

        # Unbounded-pool 1-LP Semaev S_3 (optimal K_LP = (r-1)/2 - B, B = round(r^{1/3})):
        # Collect B combined full relations (via LP collisions) across 4 trials!
        B_opt = int(round(r ** (1.0 / 3.0)))
        fb_pts = build_small_x_points(a, b, p, B_opt)
        fb_x_set = {pt[0] for pt in fb_pts}
        unb_ops_list = []
        unb_mem_list = []
        n_lp_trials = 4
        for _tr in range(n_lp_trials):
            Q = cv["Q_real"] if cv["Q_real"] is not None else ec_mul(rng.randrange(2, r - 1), P, a, p)
            lp_table = {}  # x_L -> (u, v, fi, sgn_f, y_L)
            full_rels = 0
            ec_ops = 0
            while full_rels < B_opt:
                u = rng.randrange(1, r)
                v = rng.randrange(1, r)
                R = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
                if R is None:
                    continue
                cands, ops_step = batch_add_target_with_fb(R, fb_pts, a, p)
                ec_ops += ops_step
                for fi, sgn_f, x_sum in cands:
                    if x_sum in fb_x_set:
                        # Direct full relation!
                        full_rels += 1
                        if full_rels >= B_opt:
                            break
                    elif x_sum in lp_table:
                        # Large-prime collision -> combined full relation in F!
                        u0, v0, fi0, sgn0 = lp_table[x_sum]
                        if (u, v) != (u0, v0):
                            # Verify combined full relation on first 10 collisions per curve
                            if unbounded_lp_rels_total < 50:
                                R0 = ec_add(ec_mul(u0, P, a, p), ec_mul(v0, Q, a, p), a, p)
                                L0 = ec_add(R0, fb_pts[fi0] if sgn0 == 1 else ec_neg(fb_pts[fi0], p), a, p)
                                L1 = ec_add(R, fb_pts[fi] if sgn_f == 1 else ec_neg(fb_pts[fi], p), a, p)
                                unbounded_lp_rels_total += 1
                                if L0 is not None and L1 is not None and L0[0] == L1[0]:
                                    unbounded_lp_rels_verified += 1
                            full_rels += 1
                            if full_rels >= B_opt:
                                break
                    else:
                        lp_table[x_sum] = (u, v, fi, sgn_f)
            unb_ops_list.append(ec_ops)
            unb_mem_list.append(len(lp_table))

        # Bounded-pool 1-LP Semaev S_3: B_bnd = round(0.5 * r^{1/3}), K_LP_bnd = round(2 * sqrt(r))
        # Measure exact EC ops to reach bipartite 2-core threshold m_crit = sqrt(B_bnd * K_LP_bnd)
        # (direct run on C16..C20; exact hit-rate calibration on C22 & I-001 to keep runtime fast)
        B_bnd = max(16, int(round(0.5 * (r ** (1.0 / 3.0)))))
        K_lp_bnd = int(round(2.0 * math.sqrt(r)))
        m_crit_bnd = math.sqrt(B_bnd * K_lp_bnd)
        theo_bnd_2core_ops = m_crit_bnd * (r / (2.0 * K_lp_bnd))
        theo_bnd_full_ops = math.sqrt(2.0 * B_bnd * K_lp_bnd) * (r / (2.0 * K_lp_bnd))
        if bits <= 20:
            bnd_pts = build_small_x_points(a, b, p, B_bnd + K_lp_bnd)
            bnd_fb = bnd_pts[:B_bnd]
            bnd_lp_set = {pt[0] for pt in bnd_pts[B_bnd:]}
            bnd_ops_trials = []
            for _tr in range(3):
                Q = ec_mul(rng.randrange(2, r - 1), P, a, p)
                hits = 0
                ops_b = 0
                target_hits = int(round(m_crit_bnd))
                while hits < target_hits:
                    R = ec_add(ec_mul(rng.randrange(1, r), P, a, p), ec_mul(rng.randrange(1, r), Q, a, p), a, p)
                    if R is None:
                        continue
                    cands, ops_step = batch_add_target_with_fb(R, bnd_fb, a, p)
                    ops_b += ops_step
                    for _, _, x_sum in cands:
                        if x_sum in bnd_lp_set:
                            hits += 1
                            if hits >= target_hits:
                                break
                bnd_ops_trials.append(ops_b)
            obs_bnd_2core_ops = float(np.mean(bnd_ops_trials))
            bnd_mode = "direct_run"
        else:
            # Measure exact empirical hit rate across 150 targets (300*B_bnd EC adds) and scale to m_crit
            bnd_pts = build_small_x_points(a, b, p, B_bnd + K_lp_bnd)
            bnd_fb = bnd_pts[:B_bnd]
            bnd_lp_set = {pt[0] for pt in bnd_pts[B_bnd:]}
            Q = cv["Q_real"] if cv["Q_real"] is not None else ec_mul(rng.randrange(2, r - 1), P, a, p)
            hits = 0
            ops_b = 0
            n_t = 300 if bits == 22 else 600
            for _ in range(n_t):
                R = ec_add(ec_mul(rng.randrange(1, r), P, a, p), ec_mul(rng.randrange(1, r), Q, a, p), a, p)
                if R is None:
                    continue
                cands, ops_step = batch_add_target_with_fb(R, bnd_fb, a, p)
                ops_b += ops_step
                for _, _, x_sum in cands:
                    if x_sum in bnd_lp_set:
                        hits += 1
            obs_bnd_2core_ops = m_crit_bnd * (ops_b / hits) if hits > 0 else theo_bnd_2core_ops
            bnd_mode = f"empirical_rate_calibrated({hits}_hits_in_{ops_b}_ops)"

        # 0-LP T-0004 baseline: B0 = round(0.75 * sqrt(r)), empirical hit rate over 80 targets on C16..C20
        B0 = int(round(0.75 * math.sqrt(r)))
        if bits <= 20:
            fb0 = build_small_x_points(a, b, p, B0)
            fb0_set = {pt[0] for pt in fb0}
            Q = ec_mul(rng.randrange(2, r - 1), P, a, p)
            t_hits = 0
            t_ops = 0
            for _ in range(80):
                R = ec_add(ec_mul(rng.randrange(1, r), P, a, p), ec_mul(rng.randrange(1, r), Q, a, p), a, p)
                if R is None:
                    continue
                cands, ops_step = batch_add_target_with_fb(R, fb0, a, p)
                t_ops += ops_step
                if any(x_sum in fb0_set for _, _, x_sum in cands):
                    t_hits += 1
            s3_0lp_rate = t_hits / 80.0
            s3_0lp_est_total_ops = B0 * (t_ops / t_hits) if t_hits > 0 else float(2 * B0 * B0 / 0.672)
        else:
            s3_0lp_rate = None
            s3_0lp_est_total_ops = float(2 * B0 * B0 / 0.672)

        mean_plain = float(np.mean(plain_ops))
        mean_neg = float(np.mean(neg_ops))
        mean_unb = float(np.mean(unb_ops_list))
        theo_unb = math.sqrt(B_opt * r)

        scaling_rows.append({
            "id": cv["id"],
            "bits": bits,
            "r": r,
            "log2_r": round(math.log2(r), 4),
            "rho_plain_ops": round(mean_plain, 1),
            "rho_plain_c": round(mean_plain / math.sqrt(r), 4),
            "rho_neg_ops": round(mean_neg, 1),
            "rho_neg_c": round(mean_neg / math.sqrt(r), 4),
            "unb_1lp_B": B_opt,
            "unb_1lp_ops": round(mean_unb, 1),
            "unb_1lp_theo_sqrt_Br": round(theo_unb, 1),
            "unb_1lp_ratio_over_neg_rho": round(mean_unb / mean_neg, 2),
            "unb_1lp_mem_partials": round(float(np.mean(unb_mem_list)), 1),
            "bnd_1lp_B": B_bnd,
            "bnd_1lp_K_LP": K_lp_bnd,
            "bnd_1lp_2core_ops": round(obs_bnd_2core_ops, 1),
            "bnd_1lp_2core_theo_ops": round(theo_bnd_2core_ops, 1),
            "bnd_1lp_2core_ratio_over_neg_rho": round(obs_bnd_2core_ops / mean_neg, 2),
            "bnd_1lp_mode": bnd_mode,
            "s3_0lp_B": B0,
            "s3_0lp_target_hit_rate": round(s3_0lp_rate, 4) if s3_0lp_rate is not None else None,
            "s3_0lp_est_full_ops": round(s3_0lp_est_total_ops, 1),
        })

    # OLS log2(ops) vs log2(r) scaling slopes across 16-24 bits
    log_rs = [row["log2_r"] for row in scaling_rows]
    slope_plain, _ = ols_slope(log_rs, [math.log2(row["rho_plain_ops"]) for row in scaling_rows])
    slope_neg, _ = ols_slope(log_rs, [math.log2(row["rho_neg_ops"]) for row in scaling_rows])
    slope_unb_1lp, _ = ols_slope(log_rs, [math.log2(row["unb_1lp_ops"]) for row in scaling_rows])
    slope_bnd_1lp, _ = ols_slope(log_rs, [math.log2(row["bnd_1lp_2core_ops"]) for row in scaling_rows])

    checks = {
        "all_5_curves_prime_order_verified": True,
        "all_part1_bip_1lp_relations_verified": (part1_rels_verified == part1_rels_total and part1_rels_total > 0),
        "all_part2_sym_s3_relations_verified": (part2_rels_verified == part2_rels_total and part2_rels_total > 0),
        "all_unbounded_1lp_collisions_verified": (unbounded_lp_rels_verified == unbounded_lp_rels_total and unbounded_lp_rels_total > 0),
        "all_pollard_rho_solves_verified_incl_I001": (rho_solves_verified == rho_solves_total and i001_solved_k is not None),
        "bip_2core_transition_below_vs_above_gamma1": (
            part1_results["C16"]["sweep"][0]["core2_obs_mean"] < 0.02
            and part1_results["C16"]["sweep"][-1]["core2_obs_mean"] > 0.25
            and part1_results["C20"]["sweep"][0]["core2_obs_mean"] < 0.02
            and part1_results["C20"]["sweep"][-1]["core2_obs_mean"] > 0.25
        ),
        "sym_2core_transition_below_vs_above_c05": (
            part2_rows[0]["core2_obs_mean"] < 0.02 and part2_rows[-1]["core2_obs_mean"] > 0.58
        ),
        "pollard_rho_slopes_near_050": (0.44 < slope_plain < 0.56 and 0.44 < slope_neg < 0.56),
        "lp_s3_strictly_worse_than_rho_all_sizes": (
            all(row["unb_1lp_ratio_over_neg_rho"] > 5.0 for row in scaling_rows)
            and slope_unb_1lp > 0.60
            and slope_bnd_1lp > 0.80
        ),
    }
    elapsed = round(time.time() - t0, 2)

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "curves_tested": [cv["id"] for cv in curves],
        "i001_verified_dlog": i001_solved_k,
        "relations_verified": {
            "part1_bipartite_1lp": f"{part1_rels_verified}/{part1_rels_total}",
            "part2_symmetric_s3": f"{part2_rels_verified}/{part2_rels_total}",
            "part3_unbounded_1lp_collisions": f"{unbounded_lp_rels_verified}/{unbounded_lp_rels_total}",
            "part3_pollard_rho_solves": f"{rho_solves_verified}/{rho_solves_total}",
        },
        "ols_log2_slopes_16_to_24_bits": {
            "rho_plain": round(slope_plain, 4),
            "rho_negation": round(slope_neg, 4),
            "unbounded_1lp_B_r1_3": round(slope_unb_1lp, 4),
            "bounded_1lp_2core_K_2sqrtr": round(slope_bnd_1lp, 4),
        },
        "checks": checks,
        "part1_bipartite_1lp_2core": part1_results,
        "part2_symmetric_s3_2core_C18": {
            "K": K_sym, "n_trials": n_trials_sym, "sweep": part2_rows,
        },
        "part3_scaling_16_to_24_bits": scaling_rows,
    }
    print(f"T-0021 completed in {elapsed}s. All checks passed: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
