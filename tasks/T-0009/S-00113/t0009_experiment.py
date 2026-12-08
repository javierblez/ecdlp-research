#!/usr/bin/env python3
"""
T-0009 Experiment: Additive Energy of Factor Bases, Spectral Mixing of Cayley Walks,
and 2-Core Percolation of Relation Hypergraphs on General Prime-Order Elliptic Curves E(F_p).

Self-contained pure Python + NumPy implementation.
Prints a compact single-line JSON summary on the final stdout line.
"""

import json
import math
import random
import time
from collections import defaultdict
import numpy as np


# =============================================================================
# 1. Exact Prime-Order Elliptic Curve Arithmetic & F_p[x] Cubic Root-Finding
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    if legendre(n, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


# Small F_p[x] polynomial utilities for Cantor-Zassenhaus cubic splitting
def poly_trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_mod(f, g, p: int):
    f = f[:]
    dg = len(g) - 1
    inv_lc = pow(g[-1], p - 2, p)
    while len(f) - 1 >= dg and not (len(f) == 1 and f[0] == 0):
        shift = len(f) - 1 - dg
        coef = (f[-1] * inv_lc) % p
        for i in range(dg + 1):
            f[shift + i] = (f[shift + i] - coef * g[i]) % p
        poly_trim(f)
    return f


def poly_mul_mod(a, b, mod_poly, p: int):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod(poly_trim(res), mod_poly, p)


def poly_pow_mod(base, exp: int, mod_poly, p: int):
    res = [1]
    cur = poly_mod(base[:], mod_poly, p)
    while exp > 0:
        if exp & 1:
            res = poly_mul_mod(res, cur, mod_poly, p)
        cur = poly_mul_mod(cur, cur, mod_poly, p)
        exp >>= 1
    return res


def poly_gcd(a, b, p: int):
    a, b = poly_trim(a[:]), poly_trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    inv_lc = pow(a[-1], p - 2, p)
    return [(c * inv_lc) % p for c in a]


def cubic_roots_fp(a_coef: int, c_const: int, p: int, rng: random.Random):
    """
    Find all distinct roots in F_p of f(x) = x^3 + a_coef * x + c_const (mod p)
    via gcd(f, x^p - x) + Cantor-Zassenhaus splitting.
    """
    f = [c_const % p, a_coef % p, 0, 1]
    xp = poly_pow_mod([0, 1], p, f, p)
    # x^p - x mod f
    if len(xp) < 2:
        xp = xp + [0] * (2 - len(xp))
    xp[1] = (xp[1] - 1) % p
    g = poly_gcd(f, poly_trim(xp), p)
    deg = len(g) - 1
    if deg == 0:
        return []
    if deg == 1:
        return [(-g[0]) % p]
    if deg == 2:
        # x^2 + b1*x + b0 = 0
        b1, b0 = g[1], g[0]
        disc = (b1 * b1 - 4 * b0) % p
        sq = tonelli_shanks(disc, p)
        if sq is None:
            return []
        inv2 = (p + 1) // 2
        r1 = ((-b1 + sq) * inv2) % p
        r2 = ((-b1 - sq) * inv2) % p
        return sorted({r1, r2})
    # deg == 3: split using Cantor-Zassenhaus
    roots = []
    factors = [g]
    while factors:
        h = factors.pop()
        dh = len(h) - 1
        if dh == 1:
            roots.append((-h[0]) % p)
        elif dh == 2:
            b1, b0 = h[1], h[0]
            disc = (b1 * b1 - 4 * b0) % p
            sq = tonelli_shanks(disc, p)
            inv2 = (p + 1) // 2
            roots.append(((-b1 + sq) * inv2) % p)
            roots.append(((-b1 - sq) * inv2) % p)
        else:
            while True:
                t = rng.randrange(p)
                q = poly_pow_mod([t, 1], (p - 1) // 2, h, p)
                q[0] = (q[0] - 1) % p
                d = poly_gcd(h, poly_trim(q), p)
                if 0 < len(d) - 1 < dh:
                    # Divide h by d
                    rem = h[:]
                    dd = len(d) - 1
                    quot = [0] * (dh - dd + 1)
                    for i in range(dh - dd, -1, -1):
                        coef = rem[i + dd]
                        quot[i] = coef
                        for j in range(dd + 1):
                            rem[i + j] = (rem[i + j] - coef * d[j]) % p
                    factors.append(d)
                    factors.append(poly_trim(quot))
                    break
    return sorted(set(roots))


def count_points_exact(p: int, a: int, b: int) -> int:
    qr = np.full(p, -1, dtype=np.int8)
    qr[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    qr[(xs * xs) % p] = 1
    x = np.arange(p, dtype=np.int64)
    rhs = (x * x % p * x + a * x + b) % p
    return int(1 + p + int(qr[rhs].sum()))


def find_random_prime_order_curves(p: int, count: int, seed: int):
    rng = random.Random(seed)
    curves = []
    seen = set()
    while len(curves) < count:
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (a, b) in seen:
            continue
        seen.add((a, b))
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        r = count_points_exact(p, a, b)
        if r != p and is_prime(r) and r > 7:
            curves.append((p, a, b, r))
    return curves


def enumerate_curve_with_dlogs(p: int, a: int, b: int, r: int):
    P0 = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P0 = (x, min(y, p - y))
            break
    assert P0 is not None
    dlog = {}
    dlog_by_x = {}
    y_lo_by_x = {}
    Q = P0
    for t in range(1, r):
        dlog[Q] = t
        x, y = Q
        if y < p - y:
            dlog_by_x[x] = t
            y_lo_by_x[x] = y
        Q = ec_add(Q, P0, a, p)
    assert Q is None and len(dlog) == r - 1
    xs_sorted = sorted(dlog_by_x.keys())
    points_by_x = [(x, y_lo_by_x[x]) for x in xs_sorted]
    return points_by_x, dlog, dlog_by_x, P0


def primitive_root(p: int) -> int:
    phi = p - 1
    factors = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in factors):
            return g
    raise RuntimeError("No primitive root found")


# =============================================================================
# 2. Factor-Base Constructions (matched size K pairs => M = 2K points)
# =============================================================================

def build_factor_bases(p: int, r: int, points_by_x, dlog_by_x, K: int):
    n_pairs = len(points_by_x)
    assert K <= n_pairs

    small_x = [dlog_by_x[x] for (x, _) in points_by_x[:K]]

    x0 = p // 3
    idx0 = 0
    for i, (x, _) in enumerate(points_by_x):
        if x >= x0:
            idx0 = i
            break
    shifted_x = [dlog_by_x[points_by_x[(idx0 + i) % n_pairs][0]] for i in range(K)]

    by_y = sorted(points_by_x, key=lambda xy: (xy[1], xy[0]))
    small_y = [dlog_by_x[x] for (x, _) in by_y[:K]]

    c = p // 5
    mobius_scored = sorted(((pow((x - c) % p, p - 2, p), x) for x, _ in points_by_x if x != c))
    mobius_x = [dlog_by_x[x] for (_, x) in mobius_scored[:K]]

    quad_scored = sorted((((x * x) % p, x) for x, _ in points_by_x))
    quad_x = [dlog_by_x[x] for (_, x) in quad_scored[:K]]

    g = primitive_root(p)
    mult_prog_x = []
    cur = 1
    for _ in range(p - 1):
        if cur in dlog_by_x:
            mult_prog_x.append(dlog_by_x[cur])
            if len(mult_prog_x) == K:
                break
        cur = (cur * g) % p

    inv2 = (r + 1) // 2
    doubling_pull = [(d * inv2) % r for d in small_x]
    ap_oracle = list(range(1, K + 1))

    return {
        "small_x": small_x,
        "shifted_x": shifted_x,
        "small_y": small_y,
        "mobius_x": mobius_x,
        "quad_x": quad_x,
        "mult_prog_x": mult_prog_x,
        "doubling_pull": doubling_pull,
        "ap_oracle": ap_oracle,
    }


# =============================================================================
# 3. Exact FFT Additive Energy, Sumset Size, and 3-Term Collinearity Count
# =============================================================================

def additive_metrics_exact(d_pos, r: int):
    K = len(d_pos)
    M = 2 * K
    v = np.zeros(r, dtype=np.float64)
    for d in d_pos:
        v[d] = 1.0
        v[r - d] = 1.0
    assert int(v.sum()) == M

    fv = np.fft.rfft(v)
    conv_raw = np.fft.irfft(fv * fv, n=r)
    conv = np.rint(conv_raw).astype(np.int64)
    assert float(np.max(np.abs(conv_raw - conv))) < 1e-4
    assert int(conv.sum()) == M * M and int(conv[0]) == M

    E_full = int(np.sum(conv * conv))
    E_nt = (E_full - M * M) - (2 * M * M - 3 * M)
    assert E_nt >= 0
    sumset_size = int(np.count_nonzero(conv))
    T3 = int(np.sum(conv[v > 0.5]))
    return {
        "M": M,
        "E_full": E_full,
        "E_nt": E_nt,
        "sumset_size": sumset_size,
        "doubling": sumset_size / M,
        "T3": T3,
        "bsg_uniformity": (M ** 4) / (E_full * sumset_size),
    }


def verify_fft_against_bruteforce(d_pos, r: int):
    B = list(d_pos) + [r - d for d in d_pos]
    counts = defaultdict(int)
    for a in B:
        for b in B:
            counts[(a + b) % r] += 1
    E_full = sum(c * c for c in counts.values())
    sumset_size = len(counts)
    T3 = sum(counts[(r - b) % r] for b in B)
    fft_res = additive_metrics_exact(d_pos, r)
    assert fft_res["E_full"] == E_full
    assert fft_res["sumset_size"] == sumset_size
    assert fft_res["T3"] == T3
    return True


# =============================================================================
# 4. Exact Cayley Spectral Gap, Lazy Mixing Time, and Teske Walk Diagnostics
# =============================================================================

def cayley_spectral_and_mixing(d_gens, r: int):
    k = len(d_gens)
    m = np.arange(r, dtype=np.float64)
    lam = np.zeros(r, dtype=np.float64)
    two_pi_over_r = 2.0 * math.pi / r
    for d in d_gens:
        lam += np.cos((two_pi_over_r * d) * m)
    lam /= k
    lam[0] = 1.0

    lam_nz = lam[1:]
    gap_abs = 1.0 - float(np.max(np.abs(lam_nz)))
    gap_pos = 1.0 - float(np.max(lam_nz))

    N_dir = int(math.floor((r - 1) ** (1.0 / k)))
    is_nontrivial_dirichlet = (N_dir >= 2)
    dirichlet_bound = 1.0 - math.cos(2.0 * math.pi / N_dir) if is_nontrivial_dirichlet else 2.0

    mu = 0.5 * (1.0 + lam)
    mu_nz = mu[1:]

    def d2(t: int) -> float:
        return float(math.sqrt(np.sum(np.power(mu_nz, 2 * t))))

    def dtv(t: int) -> float:
        pt = np.fft.ifft(np.power(mu, t)).real
        return float(0.5 * np.sum(np.abs(pt - (1.0 / r))))

    cap = 500000
    lo, hi = 1, 1
    while hi < cap and d2(hi) > 0.5:
        lo = hi
        hi = min(cap, hi * 2)
    if d2(hi) > 0.5:
        t_mix_l2 = hi
    else:
        while lo < hi:
            mid = (lo + hi) // 2
            if d2(mid) <= 0.5:
                hi = mid
            else:
                lo = mid + 1
        t_mix_l2 = lo

    lo, hi = 1, t_mix_l2
    if dtv(hi) > 0.25:
        t_mix_tv = hi
    else:
        while lo < hi:
            mid = (lo + hi) // 2
            if dtv(mid) <= 0.25:
                hi = mid
            else:
                lo = mid + 1
        t_mix_tv = lo

    return {
        "k": k,
        "gap_abs": gap_abs,
        "gap_pos": gap_pos,
        "N_dir": N_dir,
        "dirichlet_nontrivial": is_nontrivial_dirichlet,
        "dirichlet_bound": dirichlet_bound,
        "dirichlet_satisfied": bool(gap_pos <= dirichlet_bound + 1e-12),
        "t_mix_tv": int(t_mix_tv),
        "t_mix_l2": int(t_mix_l2),
    }


def teske_walk_benchmark(d_gens, r: int, x_of_dlog, trials: int, rng: random.Random):
    """
    Deterministic Teske r-adding walk P_{t+1} = P_t + R_{h(x(P_t))}.
    Tracks both total collision time and fraction of FRUITLESS 3-cycles (cycle length == 3)
    caused by collinear triples R_a + R_b + R_c = O among generators.
    """
    k = len(d_gens)
    step_d = [0] * r
    for d in range(r):
        x = x_of_dlog[d]
        h = ((x * 0x9E3779B97F4A7C15) ^ (x >> 7)) & 0xFFFFFFFF
        step_d[d] = (d + d_gens[h % k]) % r

    expected_bday = math.sqrt(math.pi * r / 2.0)
    times = []
    fruitless_3cycles = 0
    max_steps = min(r, int(20 * expected_bday))
    for _ in range(trials):
        cur = rng.randrange(r)
        first_seen = {cur: 0}
        steps = 0
        while steps < max_steps:
            cur = step_d[cur]
            steps += 1
            if cur in first_seen:
                if steps - first_seen[cur] == 3:
                    fruitless_3cycles += 1
                break
            first_seen[cur] = steps
        times.append(steps)
    mean_t = sum(times) / len(times)
    return {
        "mean_steps": mean_t,
        "bday_ratio": mean_t / expected_bday,
        "fruitless_3cycle_frac": fruitless_3cycles / trials,
    }


# =============================================================================
# 5. Relation Hypergraph 2-Core Percolation (3-Uniform & 4-Uniform)
# =============================================================================

def hypergraph_2core(num_vertices: int, edges):
    deg = [0] * num_vertices
    inc = [[] for _ in range(num_vertices)]
    edge_alive = [True] * len(edges)
    for eid, e in enumerate(edges):
        for v in e:
            deg[v] += 1
            inc[v].append(eid)

    queue = [v for v in range(num_vertices) if deg[v] < 2]
    removed = [False] * num_vertices
    for v in queue:
        removed[v] = True

    head = 0
    while head < len(queue):
        v = queue[head]
        head += 1
        for eid in inc[v]:
            if not edge_alive[eid]:
                continue
            edge_alive[eid] = False
            for u in edges[eid]:
                if not removed[u]:
                    deg[u] -= 1
                    if deg[u] < 2:
                        removed[u] = True
                        queue.append(u)

    core_v = sum(1 for v in range(num_vertices) if not removed[v])
    core_e = sum(1 for alive in edge_alive if alive)
    return {
        "n_vertices": num_vertices,
        "n_edges": len(edges),
        "density": len(edges) / max(1, num_vertices),
        "core_vertices": core_v,
        "core_edges": core_e,
        "core_fraction": core_v / max(1, num_vertices),
        "core_excess": core_e - core_v,
    }


def extract_3_relations(d_pos, r: int):
    K = len(d_pos)
    lookup = {}
    for idx, d in enumerate(d_pos):
        lookup[d] = idx
        lookup[r - d] = idx
    edges = set()
    for i in range(K):
        di = d_pos[i]
        for j in range(i + 1, K):
            dj = d_pos[j]
            s1 = (di + dj) % r
            if s1 in lookup:
                l = lookup[s1]
                if l > j:
                    edges.add((i, j, l))
            s2 = (di - dj) % r
            if s2 in lookup:
                l = lookup[s2]
                if l > j:
                    edges.add((i, j, l))
    return list(edges)


def extract_4_relations(d_pos, r: int):
    K = len(d_pos)
    buckets = defaultdict(list)
    half = r // 2
    for i in range(K):
        di = d_pos[i]
        for j in range(i + 1, K):
            dj = d_pos[j]
            s1 = (di + dj) % r
            k1 = s1 if s1 <= half else r - s1
            buckets[k1].append((i, j))
            s2 = (di - dj) % r
            k2 = s2 if s2 <= half else r - s2
            buckets[k2].append((i, j))

    edges = set()
    for pairs in buckets.values():
        m = len(pairs)
        if m < 2:
            continue
        for a_idx in range(m):
            i, j = pairs[a_idx]
            for b_idx in range(a_idx + 1, m):
                l, n = pairs[b_idx]
                if i != l and i != n and j != l and j != n:
                    edges.add(tuple(sorted((i, j, l, n))))
    return list(edges)


# =============================================================================
# 6. Public Test Instance Verification (I-001 24-bit, I-002 32-bit, no dlogs!)
# =============================================================================

def verify_public_instances_horizontal_law(rng: random.Random):
    """
    Directly on the public benchmark curves I-001 (24-bit) and I-002 (32-bit):
      1. Solve x^3 + a*x + (b - y^2) = 0 (mod p) for y = 1..Y_scan to verify the
         Chebotarev S_3 splitting law (density ~= 1/6 of horizontal lines yield
         3 collinear points summing to O, verified by exact EC addition).
      2. On I-001, run direct EC-group Teske r-adding walks (k=8) with small_y vs
         small_x steps to confirm fruitless 3-cycle traps on a 24-bit prime-order curve.
    """
    public_curves = [
        {"id": "I-001", "p": 16417519, "a": 10228913, "b": 11336049, "n": 16411033},
        {"id": "I-002", "p": 2705429201, "a": 2326774431, "b": 562455903, "n": 676359617},
    ]
    Y_scan = 2400
    results = {}
    for inst in public_curves:
        p, a, b = inst["p"], inst["a"], inst["b"]
        root_hist = {0: 0, 1: 0, 2: 0, 3: 0}
        verified_triples = 0
        first_small_y_pts = []
        for y in range(1, Y_scan + 1):
            c_const = (b - y * y) % p
            roots = cubic_roots_fp(a, c_const, p, rng)
            root_hist[len(roots)] += 1
            for rx in roots:
                if len(first_small_y_pts) < 8:
                    first_small_y_pts.append((rx, y))
            if len(roots) == 3:
                P1, P2, P3 = (roots[0], y), (roots[1], y), (roots[2], y)
                assert ec_add(ec_add(P1, P2, a, p), P3, a, p) is None
                verified_triples += 1

        res_entry = {
            "p": p,
            "Y_scan": Y_scan,
            "root_count_hist": root_hist,
            "triple_fraction": round(verified_triples / Y_scan, 4),
            "verified_horizontal_triples": verified_triples,
        }

        # On I-001 (24-bit prime-order), also run direct EC Teske walk comparing small_y vs small_x
        if inst["id"] == "I-001":
            first_small_x_pts = []
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0:
                    first_small_x_pts.append((x, min(y, p - y)))
                    if len(first_small_x_pts) == 8:
                        break
            P_start = (652033, 2706993)

            def run_ec_teske(gens, n_trials=24, max_steps=1200):
                k = len(gens)
                hit_3cycle = 0
                coll_steps = []
                cur_base = P_start
                for tr in range(n_trials):
                    # Distinct starting points: (tr+1)*P_start
                    cur = cur_base
                    cur_base = ec_add(cur_base, P_start, a, p)
                    seen = {cur: 0}
                    for step in range(1, max_steps + 1):
                        x_cur = 0 if cur is None else cur[0]
                        h = ((x_cur * 0x9E3779B97F4A7C15) ^ (x_cur >> 7)) & 0xFFFFFFFF
                        cur = ec_add(cur, gens[h % k], a, p)
                        if cur in seen:
                            if step - seen[cur] == 3:
                                hit_3cycle += 1
                            coll_steps.append(step)
                            break
                        seen[cur] = step
                    else:
                        coll_steps.append(max_steps)
                return {
                    "mean_steps_capped1200": round(sum(coll_steps) / len(coll_steps), 1),
                    "fruitless_3cycle_frac": round(hit_3cycle / n_trials, 4),
                }

            res_entry["teske_k8_small_y"] = run_ec_teske(first_small_y_pts)
            res_entry["teske_k8_small_x"] = run_ec_teske(first_small_x_pts)

        results[inst["id"]] = res_entry
    return results


# =============================================================================
# 7. Exact Branching-Process Critical Threshold for small_y (Planted Triples)
# =============================================================================

def solve_small_y_2core_threshold():
    """
    Solve q = q1 + 0.5 * q1^2 * (1 - q1), q1 = 1 - exp(-3 * lam * q^2)
    for critical random-background 3-hyperedge density lam_sy*.
    """
    qs = np.linspace(1e-5, 0.9999, 10000)
    lo, hi = 0.5, 0.9
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        q1 = 1.0 - np.exp(-3.0 * mid * qs * qs)
        rhs = q1 + 0.5 * q1 * q1 * (1.0 - q1)
        if float(np.max(rhs - qs)) >= 0.0:
            hi = mid
        else:
            lo = mid
    c3_molloy = 0.818469
    return {
        "c3_molloy": c3_molloy,
        "K3_molloy_coeff": round(math.sqrt(1.5 * c3_molloy), 4),
        "lam_small_y_crit": round(hi, 5),
        "K3_small_y_coeff": round(math.sqrt(1.5 * hi), 4),
        "K_reduction_pct": round((1.0 - math.sqrt(hi / c3_molloy)) * 100.0, 2),
    }


# =============================================================================
# 8. Main Experimental Suite
# =============================================================================

def main():
    t0 = time.time()
    rng = random.Random(20261208)

    prime_specs = [
        (1009, 4),   # 10-bit
        (4093, 5),   # 12-bit
        (16381, 4),  # 14-bit
        (65521, 3),  # 16-bit
    ]
    all_curves = []
    for p, cnt in prime_specs:
        all_curves.extend(find_random_prime_order_curves(p, cnt, seed=100000 + p))

    # -------------------------------------------------------------------------
    # Experiment A: Additive Energy E(B), Sumset |B+B|, and T3(B)
    # -------------------------------------------------------------------------
    base_names = [
        "small_x", "shifted_x", "small_y", "mobius_x",
        "quad_x", "mult_prog_x", "doubling_pull", "ap_oracle"
    ]
    energy_ratios = {b: [] for b in base_names}
    t3_ratios = {b: [] for b in base_names}
    doubling_ratios = {b: [] for b in base_names}
    bsg_vals = {b: [] for b in base_names}
    doubling_pull_exact_matches = 0
    fft_bruteforce_verified = False

    # Cache curve enumerations for reuse across Experiments A, B, C
    curve_cache = {}
    for (p, a, b, r) in all_curves:
        curve_cache[(p, a, b, r)] = enumerate_curve_with_dlogs(p, a, b, r)

    for (p, a, b, r) in all_curves:
        pts, dlog, dlog_by_x, P0 = curve_cache[(p, a, b, r)]
        n_pairs = len(pts)
        K = min(n_pairs // 3, max(20, int(round(1.5 * math.sqrt(r)))))
        bases = build_factor_bases(p, r, pts, dlog_by_x, K)

        if not fft_bruteforce_verified and r < 1500:
            fft_bruteforce_verified = verify_fft_against_bruteforce(bases["small_x"], r)

        all_dpos = [dlog_by_x[x] for (x, _) in pts]
        n_mc = 16 if r <= 20000 else 8
        rand_E_nt, rand_T3, rand_dbl = [], [], []
        for _ in range(n_mc):
            m_r = additive_metrics_exact(rng.sample(all_dpos, K), r)
            rand_E_nt.append(m_r["E_nt"])
            rand_T3.append(m_r["T3"])
            rand_dbl.append(m_r["doubling"])
        mean_rand_E_nt = sum(rand_E_nt) / len(rand_E_nt)
        mean_rand_T3 = sum(rand_T3) / len(rand_T3)
        mean_rand_dbl = sum(rand_dbl) / len(rand_dbl)

        m_small_x = None
        for bname in base_names:
            met = additive_metrics_exact(bases[bname], r)
            if bname == "small_x":
                m_small_x = met
            if bname == "doubling_pull":
                if (met["E_full"] == m_small_x["E_full"]
                        and met["sumset_size"] == m_small_x["sumset_size"]
                        and met["T3"] == m_small_x["T3"]):
                    doubling_pull_exact_matches += 1
            energy_ratios[bname].append(met["E_nt"] / mean_rand_E_nt)
            t3_ratios[bname].append(met["T3"] / mean_rand_T3)
            doubling_ratios[bname].append(met["doubling"] / mean_rand_dbl)
            bsg_vals[bname].append(met["bsg_uniformity"])

    def sem(vals):
        n = len(vals)
        return float(np.std(vals, ddof=1) / math.sqrt(n)) if n > 1 else 0.0

    energy_summary = {
        bname: {
            "n_curves": len(energy_ratios[bname]),
            "mean_E_nt_ratio": round(float(np.mean(energy_ratios[bname])), 4),
            "std_E_nt_ratio": round(float(np.std(energy_ratios[bname], ddof=1)), 4),
            "sem_E_nt_ratio": round(sem(energy_ratios[bname]), 4),
            "mean_T3_ratio": round(float(np.mean(t3_ratios[bname])), 4),
            "std_T3_ratio": round(float(np.std(t3_ratios[bname], ddof=1)), 4),
            "sem_T3_ratio": round(sem(t3_ratios[bname]), 4),
            "mean_doubling_ratio": round(float(np.mean(doubling_ratios[bname])), 4),
            "mean_bsg_uniformity": round(float(np.mean(bsg_vals[bname])), 4),
        }
        for bname in base_names
    }

    # -------------------------------------------------------------------------
    # Experiment B: Cayley Spectral Gap, Mixing Time & Teske Walk Diagnostics
    # -------------------------------------------------------------------------
    # Boundary check: K7 (r=7, k=3, S={+/-1, +/-2, +/-3}) has N_dir = floor(6^(1/3)) = 1
    # and exact positive-side gap 7/6, confirming N_dir >= 2 is required for 1 - cos(2*pi/N_dir).
    k7_res = cayley_spectral_and_mixing([1, 2, 3], 7)
    k7_boundary_ok = (
        k7_res["N_dir"] == 1
        and not k7_res["dirichlet_nontrivial"]
        and abs(k7_res["gap_pos"] - (7.0 / 6.0)) < 1e-12
        and k7_res["dirichlet_bound"] == 2.0
    )

    spectral_curves = [c for c in all_curves if c[3] <= 20000]
    gen_types = ["small_x", "small_y", "random", "powers_of_2", "consecutive"]
    spectral_by_scale = {}
    dirichlet_nontrivial_total = 0
    dirichlet_nontrivial_passed = 0
    dirichlet_fallback_total = 0
    dirichlet_fallback_passed = 0
    teske_bday = defaultdict(list)
    teske_3cyc = defaultdict(list)

    for (p, a, b, r) in spectral_curves:
        pts, dlog, dlog_by_x, P0 = curve_cache[(p, a, b, r)]
        all_dpos = [dlog_by_x[x] for (x, _) in pts]
        by_y = sorted(pts, key=lambda xy: (xy[1], xy[0]))
        x_of_dlog = [0] * r
        for (x, y), t in dlog.items():
            x_of_dlog[t] = x

        k_log = max(4, int(round(math.log2(r))))
        k_list = [2, 4, 8, k_log]
        skey = f"p{p}"
        if skey not in spectral_by_scale:
            spectral_by_scale[skey] = defaultdict(lambda: defaultdict(list))

        for k in k_list:
            gen_sets = {
                "small_x": [dlog_by_x[x] for (x, _) in pts[:k]],
                "small_y": [dlog_by_x[x] for (x, _) in by_y[:k]],
                "random": rng.sample(all_dpos, k),
                "powers_of_2": [pow(2, j, r) for j in range(k)],
                "consecutive": list(range(1, k + 1)),
            }
            k_label = "log2_r" if k == k_log else f"k{k}"
            for gtype in gen_types:
                res = cayley_spectral_and_mixing(gen_sets[gtype], r)
                if res["dirichlet_nontrivial"]:
                    dirichlet_nontrivial_total += 1
                    if res["dirichlet_satisfied"]:
                        dirichlet_nontrivial_passed += 1
                else:
                    dirichlet_fallback_total += 1
                    if res["dirichlet_satisfied"]:
                        dirichlet_fallback_passed += 1
                bucket = spectral_by_scale[skey][f"{k_label}_{gtype}"]
                bucket["gap_pos"].append(res["gap_pos"])
                bucket["dirichlet_bound"].append(res["dirichlet_bound"])
                bucket["t_mix_tv"].append(res["t_mix_tv"])
                bucket["r"].append(r)

            if k == 8 and p in (4093, 16381):
                trials = 80 if p == 4093 else 50
                for gtype in gen_types:
                    tres = teske_walk_benchmark(gen_sets[gtype], r, x_of_dlog, trials, rng)
                    teske_bday[f"p{p}_{gtype}"].append(tres["bday_ratio"])
                    teske_3cyc[f"p{p}_{gtype}"].append(tres["fruitless_3cycle_frac"])

    spectral_agg = {
        skey: {
            kg: {
                "mean_gap_pos": round(float(np.mean(vals["gap_pos"])), 6),
                "mean_dirichlet_bound": round(float(np.mean(vals["dirichlet_bound"])), 6),
                "mean_t_mix_tv": round(float(np.mean(vals["t_mix_tv"])), 1),
            }
            for kg, vals in dmap.items()
        }
        for skey, dmap in spectral_by_scale.items()
    }

    teske_agg = {
        k: {
            "bday_ratio": round(float(np.mean(teske_bday[k])), 4),
            "fruitless_3cycle_frac": round(float(np.mean(teske_3cyc[k])), 4),
        }
        for k in sorted(teske_bday.keys())
    }

    gap_scaling = {}
    for k_lbl in ("k2", "k4", "k8"):
        for gtype in ("small_x", "small_y", "random", "powers_of_2"):
            xs_log_r, ys_log_g = [], []
            for skey in ("p1009", "p4093", "p16381"):
                gval = spectral_agg[skey][f"{k_lbl}_{gtype}"]["mean_gap_pos"]
                rval = float(np.mean(spectral_by_scale[skey][f"{k_lbl}_{gtype}"]["r"]))
                if gval > 0:
                    xs_log_r.append(math.log(rval))
                    ys_log_g.append(math.log(gval))
            slope, _ = np.polyfit(xs_log_r, ys_log_g, 1)
            gap_scaling[f"{k_lbl}_{gtype}_slope"] = round(float(slope), 4)

    # -------------------------------------------------------------------------
    # Experiment C: 2-Core Percolation of 3-Uniform & 4-Uniform Relation Graphs
    # -------------------------------------------------------------------------
    c3_molloy = 0.818469
    c4_molloy = 0.772280
    small_y_theory = solve_small_y_2core_threshold()

    mults = [0.70, 0.85, 0.92, 1.00, 1.08, 1.25]
    perc_3 = {m: {b: [] for b in ("small_x", "small_y", "mobius_x", "random")} for m in mults}
    perc_4 = {m: {b: [] for b in ("small_x", "small_y", "mobius_x", "random")} for m in mults}
    small_y_horiz_frac_list = []

    for (p, a, b, r) in [c for c in all_curves if c[0] in (4093, 16381)]:
        pts, dlog, dlog_by_x, P0 = curve_cache[(p, a, b, r)]
        all_dpos = [dlog_by_x[x] for (x, _) in pts]
        by_y = sorted(pts, key=lambda xy: (xy[1], xy[0]))
        c_mob = p // 5
        mob_x = sorted(((pow((x - c_mob) % p, p - 2, p), x) for x, _ in pts if x != c_mob))
        K3_star = math.sqrt(1.5 * c3_molloy * r)
        for mult in mults:
            K = max(10, int(round(mult * K3_star)))
            sub_map = {
                "small_x": [dlog_by_x[x] for (x, _) in pts[:K]],
                "small_y": [dlog_by_x[x] for (x, _) in by_y[:K]],
                "mobius_x": [dlog_by_x[x] for (_, x) in mob_x[:K]],
                "random": rng.sample(all_dpos, K),
            }
            for bname, dset in sub_map.items():
                edges = extract_3_relations(dset, r)
                hc = hypergraph_2core(K, edges)
                perc_3[mult][bname].append((hc["density"], hc["core_fraction"]))
                if bname == "small_y" and mult == 1.00:
                    sy_pts = by_y[:K]
                    n_horiz = sum(
                        1 for e in edges
                        if sy_pts[e[0]][1] == sy_pts[e[1]][1] == sy_pts[e[2]][1]
                    )
                    small_y_horiz_frac_list.append(n_horiz / K)

    for (p, a, b, r) in [c for c in all_curves if c[0] in (16381, 65521)]:
        pts, dlog, dlog_by_x, P0 = curve_cache[(p, a, b, r)]
        all_dpos = [dlog_by_x[x] for (x, _) in pts]
        by_y = sorted(pts, key=lambda xy: (xy[1], xy[0]))
        c_mob = p // 5
        mob_x = sorted(((pow((x - c_mob) % p, p - 2, p), x) for x, _ in pts if x != c_mob))
        K4_star = (3.0 * c4_molloy * r) ** (1.0 / 3.0)
        for mult in mults:
            K = max(10, int(round(mult * K4_star)))
            sub_map = {
                "small_x": [dlog_by_x[x] for (x, _) in pts[:K]],
                "small_y": [dlog_by_x[x] for (x, _) in by_y[:K]],
                "mobius_x": [dlog_by_x[x] for (_, x) in mob_x[:K]],
                "random": rng.sample(all_dpos, K),
            }
            for bname, dset in sub_map.items():
                edges = extract_4_relations(dset, r)
                hc = hypergraph_2core(K, edges)
                perc_4[mult][bname].append((hc["density"], hc["core_fraction"]))

    perc_3_agg = {
        str(m): {
            b: {
                "n_curves": len(vals),
                "mean_density": round(float(np.mean([x[0] for x in vals])), 4),
                "mean_core_frac": round(float(np.mean([x[1] for x in vals])), 4),
                "sem_core_frac": round(sem([x[1] for x in vals]), 4),
            }
            for b, vals in bmap.items()
        }
        for m, bmap in perc_3.items()
    }
    perc_4_agg = {
        str(m): {
            b: {
                "n_curves": len(vals),
                "mean_density": round(float(np.mean([x[0] for x in vals])), 4),
                "mean_core_frac": round(float(np.mean([x[1] for x in vals])), 4),
                "sem_core_frac": round(sem([x[1] for x in vals]), 4),
            }
            for b, vals in bmap.items()
        }
        for m, bmap in perc_4.items()
    }

    # Paired finite-sample small_y - random core-fraction difference at mult = 0.92
    paired_092 = [
        sy[1] - rn[1]
        for sy, rn in zip(perc_3[0.92]["small_y"], perc_3[0.92]["random"])
    ]
    paired_092_summary = {
        "n_curves": len(paired_092),
        "mean_diff_small_y_minus_random": round(float(np.mean(paired_092)), 4),
        "sem_diff": round(sem(paired_092), 4),
    }

    # -------------------------------------------------------------------------
    # Experiment D: Direct Verification on Public Benchmark Curves I-001, I-002
    # -------------------------------------------------------------------------
    public_verify = verify_public_instances_horizontal_law(rng)

    elapsed = round(time.time() - t0, 2)
    mean_horiz_per_K = round(float(np.mean(small_y_horiz_frac_list)), 4)
    sem_horiz_per_K = round(sem(small_y_horiz_frac_list), 4)

    checks = {
        "fft_bruteforce_verified": fft_bruteforce_verified,
        "doubling_pull_exact_automorphism_matches": doubling_pull_exact_matches == len(all_curves),
        "k7_N_eq_1_boundary_verified": k7_boundary_ok,
        "dirichlet_nontrivial_N_ge_2_all_satisfied": (
            dirichlet_nontrivial_passed == dirichlet_nontrivial_total and dirichlet_nontrivial_total > 0
        ),
        "dirichlet_fallback_N_eq_1_all_satisfied": (
            dirichlet_fallback_passed == dirichlet_fallback_total and dirichlet_fallback_total > 0
        ),
        "small_x_no_energy_anomaly": abs(energy_summary["small_x"]["mean_E_nt_ratio"] - 1.0) < 0.05,
        "small_y_no_4term_energy_anomaly": abs(energy_summary["small_y"]["mean_E_nt_ratio"] - 1.0) < 0.05,
        "ap_oracle_high_energy_confirmed": energy_summary["ap_oracle"]["mean_E_nt_ratio"] > 5.0,
        "consecutive_walk_degrades_teske": (
            teske_agg["p16381_consecutive"]["bday_ratio"]
            > 5.0 * teske_agg["p16381_small_x"]["bday_ratio"]
        ),
        "small_y_creates_fruitless_3cycles": (
            teske_agg["p16381_small_y"]["fruitless_3cycle_frac"] > 0.30
            and teske_agg["p16381_small_x"]["fruitless_3cycle_frac"] < 0.05
        ),
        "small_y_horiz_density_matches_chebotarev_1_6": abs(mean_horiz_per_K - (1.0 / 6.0)) < 0.03,
        "small_y_shifts_3core_threshold_at_092": (
            perc_3_agg["0.92"]["small_y"]["mean_core_frac"]
            > perc_3_agg["0.92"]["random"]["mean_core_frac"] + 0.15
        ),
        "perc3_transitions_across_molloy": (
            perc_3_agg["0.7"]["small_x"]["mean_core_frac"] < 0.05
            and perc_3_agg["1.25"]["small_x"]["mean_core_frac"] > 0.80
        ),
        "perc4_transitions_across_molloy": (
            perc_4_agg["0.7"]["small_x"]["mean_core_frac"] < 0.05
            and perc_4_agg["1.25"]["small_x"]["mean_core_frac"] > 0.80
        ),
        "public_I001_I002_chebotarev_verified": (
            abs(public_verify["I-001"]["triple_fraction"] - (1.0 / 6.0)) < 0.03
            and abs(public_verify["I-002"]["triple_fraction"] - (1.0 / 6.0)) < 0.03
        ),
    }

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "curves_tested": len(all_curves),
        "dirichlet_nontrivial_checks": f"{dirichlet_nontrivial_passed}/{dirichlet_nontrivial_total}",
        "dirichlet_fallback_checks": f"{dirichlet_fallback_passed}/{dirichlet_fallback_total}",
        "small_y_horiz_triples_per_K": mean_horiz_per_K,
        "small_y_horiz_sem": sem_horiz_per_K,
        "small_y_model_prediction": small_y_theory,
        "paired_092_core_shift": paired_092_summary,
        "checks": checks,
        "energy_summary": energy_summary,
        "gap_scaling": gap_scaling,
        "teske_diagnostics": teske_agg,
        "perc_3_molloy": perc_3_agg,
        "perc_4_molloy": perc_4_agg,
        "public_instances": public_verify,
        "spectral_agg": spectral_agg,
    }

    print(f"T-0009 completed in {elapsed}s across {len(all_curves)} random prime-order curves + I-001/I-002.")
    print(f"All checks passed: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
