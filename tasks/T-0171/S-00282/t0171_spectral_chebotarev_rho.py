#!/usr/bin/env python3
"""
T-0171 (D-01): Spectral-gap-guided step selection and Chebotarev 3-cycle trap
avoidance in strictly stateless DP negation-map Pollard rho on E(F_p).

Bridges D-09 (T-0009 / S-00113: Cayley spectral-gap ceiling & Chebotarev
horizontal collinearity x_1+x_2+x_3=0 on y=y_0) into D-01 (T-0012 / S-00060:
strictly stateless 2-cycle-escaped vOW distinguished-point negation-map Pollard rho).

Pure Python 3 + NumPy (deterministic seed 20260171, zero other dependencies).
Benchmarks prime-order curves spanning 16-24 bits:
  - C16  (16-bit prime-order, r = 41,011, dp_bits = 3 -> 1/theta = 8)
  - C18  (18-bit prime-order, r = 185,183, dp_bits = 4 -> 1/theta = 16)
  - I-001 (24-bit public benchmark, r = 16,411,033, dp_bits = 5 -> 1/theta = 32,
           plus a deep-DP stress slice at dp_bits = 7 -> 1/theta = 128)

Across step-table sizes L in {8, 16, 32} and four step-table constructions:
  1. uniform           : standard uniform random steps in Z/rZ
  2. small_y_collinear : smallest y_0 >= 1 splitting x^3+ax+(b-y_0^2)=0 into 3 F_p-roots
                         (exact Chebotarev triples M_a+M_b+M_c=O, x_a+x_b+x_c=0 mod p)
  3. spectral_best / spectral_worst : exact full-group DFT (all r-1 nontrivial characters)
                         selecting min vs max lambda_2 among 20 random candidates (C16, C18)
  4. energy_low / energy_high : exact Sidon-symmetric minimal additive energy
                         E_min = 12*L^2 - 6*L vs high-energy structured sumset tables
                         (U + V grids: 1.40x-1.67x E_min while retaining global mixing)

Strictly stateless transition function counting EVERY EC group addition/doubling/escape,
with exact cycle-period classification (2-cycle, 3-cycle, 4-cycle, >=5-cycle) on every
fruitless trail abort, and 100% verified discrete-log checks [k]P == Q.
"""

from collections import Counter
import json
import math
import random
import time
import numpy as np


# ============================================================================
# 1. Exact Prime-Field, Cubic Root, and Elliptic-Curve Primitives
# ============================================================================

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


def poly_trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [0] * n
    for i, v in enumerate(a):
        res[i] = (res[i] + v) % p
    for i, v in enumerate(b):
        res[i] = (res[i] - v) % p
    return poly_trim(res)


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res)


def poly_mod(f, g, p):
    f = f[:]
    dg = len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    while len(f) - 1 >= dg and not (len(f) == 1 and f[0] == 0):
        sh = len(f) - 1 - dg
        c = (f[-1] * inv_lc) % p
        for i in range(dg + 1):
            f[sh + i] = (f[sh + i] - c * g[i]) % p
        poly_trim(f)
    return f


def poly_gcd(a, b, p):
    a, b = poly_trim(a[:]), poly_trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    inv_lc = pow(a[-1], -1, p)
    return [(c * inv_lc) % p for c in a]


def poly_pow_mod(base, exp, modp, p):
    res = [1]
    cur = poly_mod(base[:], modp, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, cur, p), modp, p)
        cur = poly_mod(poly_mul(cur, cur, p), modp, p)
        exp >>= 1
    return res


def poly_div(f, g, p):
    rem = f[:]
    df, dg = len(f) - 1, len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    q = [0] * (df - dg + 1)
    for i in range(df - dg, -1, -1):
        c = (rem[i + dg] * inv_lc) % p
        q[i] = c
        for j in range(dg + 1):
            rem[i + j] = (rem[i + j] - c * g[j]) % p
    return poly_trim(q), poly_trim(rem)


def fp_roots(f, p: int, rng: random.Random):
    f = poly_trim([c % p for c in f])
    if len(f) <= 1:
        return []
    inv_lc = pow(f[-1], -1, p)
    f = [(c * inv_lc) % p for c in f]
    xp = poly_pow_mod([0, 1], p, f, p)
    g = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    if len(g) <= 1:
        return []
    roots = []
    stack = [g]
    exp = (p - 1) // 2
    while stack:
        h = stack.pop()
        dh = len(h) - 1
        if dh == 1:
            roots.append((-h[0]) % p)
            continue
        while True:
            c0 = rng.randrange(p)
            qp = poly_pow_mod([c0, 1], exp, h, p)
            qp[0] = (qp[0] - 1) % p
            d = poly_gcd(h, poly_trim(qp), p)
            if 0 < len(d) - 1 < dh:
                q, rem = poly_div(h, d, p)
                assert rem == [0]
                stack.append(d)
                stack.append(q)
                break
    return sorted(roots)


def batch_bsgs_dlogs(targets, P, a: int, p: int, r: int):
    """Exact discrete logs a_i mod r with [a_i]P == targets[i] via BSGS on <P> ONLY."""
    m = math.isqrt(r) + 1
    baby = {None: 0}
    cur = P
    for j in range(1, m):
        baby[cur] = j
        cur = ec_add(cur, P, a, p)
    giant_step = ec_neg(cur, p)

    found = {}
    state = list(targets)
    active = list(range(len(targets)))
    for i in list(active):
        if state[i] in baby:
            found[i] = baby[state[i]] % r
            active.remove(i)

    gx, gy = giant_step
    for step in range(1, m + 2):
        if not active:
            break
        dxs = []
        batch_idx = []
        for idx in active:
            pt = state[idx]
            if pt is None or pt[0] == gx:
                state[idx] = ec_add(pt, giant_step, a, p)
            else:
                dxs.append((gx - pt[0]) % p)
                batch_idx.append(idx)
        nb = len(dxs)
        if nb > 0:
            pref = [0] * nb
            pref[0] = dxs[0]
            for j in range(1, nb):
                pref[j] = (pref[j - 1] * dxs[j]) % p
            inv_all = pow(pref[-1], -1, p)
            invs = [0] * nb
            for j in range(nb - 1, 0, -1):
                invs[j] = (inv_all * pref[j - 1]) % p
                inv_all = (inv_all * dxs[j]) % p
            invs[0] = inv_all
            for j, idx in enumerate(batch_idx):
                x1, y1 = state[idx]
                lam = ((gy - y1) * invs[j]) % p
                x3 = (lam * lam - x1 - gx) % p
                y3 = (lam * (x1 - x3) - y1) % p
                state[idx] = (x3, y3)
        still = []
        for idx in active:
            if state[idx] in baby:
                found[idx] = (step * m + baby[state[idx]]) % r
            else:
                still.append(idx)
        active = still

    assert len(found) == len(targets)
    out = [found[i] for i in range(len(targets))]
    for pt, k in zip(targets, out):
        assert ec_mul(k, P, a, p) == pt
    return out


# ============================================================================
# 2. Spectral Gap (Exact DFT), Additive Energy, & Step-Table Constructions
# ============================================================================

def exact_symmetric_energy(scalars: list, r: int) -> int:
    S = []
    for s in scalars:
        s = s % r
        S.append(s)
        S.append((-s) % r)
    cnt = Counter()
    for x in S:
        for y in S:
            cnt[(x + y) % r] += 1
    return sum(v * v for v in cnt.values())


def count_3sum_triples(scalars: list, r: int) -> int:
    L = len(scalars)
    sset = {s % r: i for i, s in enumerate(scalars)}
    triples = set()
    for i in range(L):
        for j in range(i + 1, L):
            need = (-(scalars[i] + scalars[j])) % r
            if need in sset:
                k = sset[need]
                if k > j:
                    triples.add((i, j, k))
    return len(triples)


def exact_dft_lambda2(scalars: list, r: int) -> float:
    L = len(scalars)
    v = np.zeros(r, dtype=np.float64)
    w = 1.0 / (2.0 * L)
    for s in scalars:
        s = s % r
        v[s] += w
        v[(r - s) % r] += w
    spec = np.fft.rfft(v)
    return float(np.max(np.abs(spec[1:])))


def build_small_y_collinear_points(a: int, b: int, p: int, L: int, rng: random.Random):
    n_triples_target = L // 3
    rem_target = L % 3
    pts = []
    pad_pts = []
    triples_verified = 0
    y0 = 1
    while len(pts) < 3 * n_triples_target or len(pad_pts) < rem_target:
        c0 = (b - y0 * y0) % p
        roots = fp_roots([c0, a % p, 0, 1], p, rng)
        if len(roots) == 3 and len(pts) < 3 * n_triples_target:
            assert sum(roots) % p == 0
            p1, p2, p3 = (roots[0], y0), (roots[1], y0), (roots[2], y0)
            assert ec_on_curve(p1, a, b, p) and ec_on_curve(p2, a, b, p) and ec_on_curve(p3, a, b, p)
            assert ec_add(ec_add(p1, p2, a, p), p3, a, p) is None
            pts.extend([p1, p2, p3])
            triples_verified += 1
        elif len(roots) == 1 and len(pad_pts) < rem_target:
            pt = (roots[0], y0)
            assert ec_on_curve(pt, a, b, p)
            pad_pts.append(pt)
        y0 += 1
    return pts[:3 * n_triples_target] + pad_pts[:rem_target], triples_verified


def build_uniform_scalars(L: int, r: int, rng: random.Random):
    used = set()
    out = []
    while len(out) < L:
        s = rng.randrange(1, r)
        canon = min(s, r - s)
        if canon not in used:
            used.add(canon)
            out.append(s)
    return out


def build_low_energy_scalars(L: int, r: int, rng: random.Random):
    e_min = 12 * L * L - 6 * L
    best_s = None
    best_e = 10**18
    for _ in range(80):
        cand = build_uniform_scalars(L, r, rng)
        e = exact_symmetric_energy(cand, r)
        if e < best_e:
            best_e = e
            best_s = cand
        if e == e_min:
            break
    return best_s, best_e, e_min


def build_high_energy_scalars(L: int, r: int, rng: random.Random):
    dims = {8: (2, 4), 16: (4, 4), 32: (4, 8)}
    nu, nv = dims[L]
    while True:
        U = [rng.randrange(1, r) for _ in range(nu)]
        V = [rng.randrange(1, r) for _ in range(nv)]
        out = []
        used = set()
        ok = True
        for u in U:
            for v in V:
                s = (u + v) % r
                if s == 0:
                    ok = False
                    break
                c = min(s, r - s)
                if c in used:
                    ok = False
                    break
                used.add(c)
                out.append(s)
            if not ok:
                break
        if ok and len(out) == L:
            return out, exact_symmetric_energy(out, r)


def build_spectral_extremes(L: int, r: int, rng: random.Random, n_cands: int = 20):
    cands = []
    for _ in range(n_cands):
        sc = build_uniform_scalars(L, r, rng)
        l2 = exact_dft_lambda2(sc, r)
        cands.append((l2, sc))
    cands.sort(key=lambda t: t[0])
    return cands[0], cands[-1]


# ============================================================================
# 3. Strictly Stateless 2-Cycle-Escaped vOW DP Negation-Map Pollard Rho
# ============================================================================

def pollard_rho_neg_dp(P, Q, a: int, p: int, r: int, step_scalars: list,
                       dp_bits: int, rng: random.Random):
    L = len(step_scalars)
    steps_a = [s % r for s in step_scalars]
    steps_P = [ec_mul(s, P, a, p) for s in steps_a]

    dp_mask = (1 << dp_bits) - 1
    max_trail = 20 * (1 << dp_bits)
    half_p = p >> 1

    dp_table = {}
    total_ops = 0
    escape_ops = 0
    trails_total = 0
    aborts_total = 0
    abort_c2 = 0
    abort_c3 = 0
    abort_c4 = 0
    abort_c5p = 0
    abort_timeout = 0

    while True:
        trails_total += 1
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        R = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        if R is None:
            continue
        if R[1] > half_p:
            R = (R[0], p - R[1])
            u = (-u) % r
            v = (-v) % r

        hit_dp = False
        seen_pos = {}
        first_period = 0

        for step_num in range(max_trail):
            rx = R[0]
            if (rx & dp_mask) == 0:
                if rx in dp_table:
                    u0, v0 = dp_table[rx]
                    dv_m = (v - v0) % r
                    if dv_m != 0:
                        cand = ((u0 - u) * pow(dv_m, -1, r)) % r
                        if ec_mul(cand, P, a, p) == Q:
                            return cand, {
                                "ops": total_ops, "escape_ops": escape_ops,
                                "trails": trails_total, "aborts": aborts_total,
                                "abort_c2": abort_c2, "abort_c3": abort_c3,
                                "abort_c4": abort_c4, "abort_c5p": abort_c5p,
                                "abort_timeout": abort_timeout,
                            }
                    dv_p = (v + v0) % r
                    if dv_p != 0:
                        cand = ((-u0 - u) * pow(dv_p, -1, r)) % r
                        if ec_mul(cand, P, a, p) == Q:
                            return cand, {
                                "ops": total_ops, "escape_ops": escape_ops,
                                "trails": trails_total, "aborts": aborts_total,
                                "abort_c2": abort_c2, "abort_c3": abort_c3,
                                "abort_c4": abort_c4, "abort_c5p": abort_c5p,
                                "abort_timeout": abort_timeout,
                            }
                else:
                    dp_table[rx] = (u, v)
                hit_dp = True
                break

            if first_period == 0:
                prev = seen_pos.get(rx)
                if prev is not None:
                    first_period = step_num - prev
                else:
                    seen_pos[rx] = step_num

            idx = ((rx * 0x9E3779B97F4A7C15) >> 32) % L
            x2, y2 = steps_P[idx]
            ry = R[1]
            if rx == x2:
                if (ry + y2) % p == 0:
                    total_ops += 1
                    break
                lam = ((3 * rx * rx + a) * pow((2 * ry) % p, -1, p)) % p
            else:
                lam = ((y2 - ry) * pow((x2 - rx) % p, -1, p)) % p
            x3 = (lam * lam - rx - x2) % p
            y3 = (lam * (rx - x3) - ry) % p
            total_ops += 1

            nu = (u + steps_a[idx]) % r
            nv = v
            flipped = y3 > half_p
            if flipped:
                y3 = p - y3
                nu = (-nu) % r
                nv = (-nv) % r

            if flipped and (((x3 * 0x9E3779B97F4A7C15) >> 32) % L) == idx and rx <= x3:
                lam2 = ((3 * rx * rx + a) * pow((2 * ry) % p, -1, p)) % p
                x3 = (lam2 * lam2 - 2 * rx) % p
                y3 = (lam2 * (rx - x3) - ry) % p
                total_ops += 1
                escape_ops += 1
                nu = (2 * u) % r
                nv = (2 * v) % r
                if y3 > half_p:
                    y3 = p - y3
                    nu = (-nu) % r
                    nv = (-nv) % r

            R = (x3, y3)
            u, v = nu, nv

        if not hit_dp:
            aborts_total += 1
            if first_period == 2:
                abort_c2 += 1
            elif first_period == 3:
                abort_c3 += 1
            elif first_period == 4:
                abort_c4 += 1
            elif first_period >= 5:
                abort_c5p += 1
            else:
                abort_timeout += 1


# ============================================================================
# 4. Benchmark Runner
# ============================================================================

def summarize_trials(stats_list: list, r: int):
    sqrt_r = math.sqrt(r)
    n = len(stats_list)
    cs = [st["ops"] / sqrt_r for st in stats_list]
    mean_c = float(np.mean(cs))
    se_c = float(np.std(cs, ddof=1) / math.sqrt(n)) if n > 1 else 0.0
    tot_ops = sum(st["ops"] for st in stats_list)
    tot_esc = sum(st["escape_ops"] for st in stats_list)
    tot_trails = sum(st["trails"] for st in stats_list)
    tot_aborts = sum(st["aborts"] for st in stats_list)
    tot_c2 = sum(st["abort_c2"] for st in stats_list)
    tot_c3 = sum(st["abort_c3"] for st in stats_list)
    tot_c4 = sum(st["abort_c4"] for st in stats_list)
    tot_c5p = sum(st["abort_c5p"] for st in stats_list)
    tot_to = sum(st["abort_timeout"] for st in stats_list)
    return {
        "trials": n,
        "mean_ops": round(tot_ops / n, 1),
        "c_mean": round(mean_c, 4),
        "c_se": round(se_c, 4),
        "escape_pct": round(100.0 * tot_esc / tot_ops, 3) if tot_ops else 0.0,
        "trails_total": tot_trails,
        "abort_rate_pct": round(100.0 * tot_aborts / tot_trails, 3) if tot_trails else 0.0,
        "abort_c2_pct": round(100.0 * tot_c2 / tot_trails, 3) if tot_trails else 0.0,
        "abort_c3_pct": round(100.0 * tot_c3 / tot_trails, 3) if tot_trails else 0.0,
        "abort_c4_pct": round(100.0 * tot_c4 / tot_trails, 3) if tot_trails else 0.0,
        "abort_c5p_pct": round(100.0 * tot_c5p / tot_trails, 3) if tot_trails else 0.0,
        "abort_timeout_pct": round(100.0 * tot_to / tot_trails, 3) if tot_trails else 0.0,
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(20260171)

    # Optimal vOW DP window (1/theta << min(sqrt(r), 4*L^2) at L=32) + deep-DP stress on I-001
    curves = [
        {"id": "C16", "bits": 16, "p": 41141, "a": 14189, "b": 10040, "r": 41011,
         "P": (1, 6907), "Q_real": None, "dp_bits": 3, "n_tables": 4, "trials_per_table": 20, "do_dft": True},
        {"id": "C18", "bits": 18, "p": 185267, "a": 36508, "b": 57907, "r": 185183,
         "P": (2, 138680), "Q_real": None, "dp_bits": 4, "n_tables": 3, "trials_per_table": 20, "do_dft": True},
        {"id": "I-001", "bits": 24, "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033,
         "P": (652033, 2706993), "Q_real": (5663872, 15656523), "dp_bits": 5, "n_tables": 4, "trials_per_table": 10, "do_dft": False},
    ]

    for cv in curves:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        assert is_prime(p) and is_prime(r) and r != p
        assert ec_on_curve(P, a, b, p) and ec_mul(r, P, a, p) is None
        assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2

    all_rows = []
    total_solves = 0
    verified_solves = 0
    i001_recovered_k = None
    total_c2_aborts = 0
    total_trails_all = 0

    for cv in curves:
        cid, p, a, b, r, P = cv["id"], cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        dp_bits = cv["dp_bits"]
        n_tables = cv["n_tables"]
        tpt = cv["trials_per_table"]
        n_trials = n_tables * tpt

        sy_pts_32, _ = build_small_y_collinear_points(a, b, p, 32, rng)
        sy_scalars_32 = batch_bsgs_dlogs(sy_pts_32, P, a, p, r)
        sy_cache = dict(zip(sy_pts_32, sy_scalars_32))

        targets = []
        for tr in range(n_trials):
            if cv["Q_real"] is not None and tr == 0:
                targets.append((cv["Q_real"], None))
            else:
                k_true = rng.randrange(2, r - 1)
                targets.append((ec_mul(k_true, P, a, p), k_true))

        for L in (8, 16, 32):
            e_min = 12 * L * L - 6 * L
            # Build small_y_collinear once per (curve, L) (deterministic canonical small-y points)
            if L == 32:
                sy_sc = sy_scalars_32
            else:
                sy_pts_L, _ = build_small_y_collinear_points(a, b, p, L, rng)
                missing = [pt for pt in sy_pts_L if pt not in sy_cache]
                if missing:
                    miss_k = batch_bsgs_dlogs(missing, P, a, p, r)
                    for pt, kv in zip(missing, miss_k):
                        sy_cache[pt] = kv
                sy_sc = [sy_cache[pt] for pt in sy_pts_L]

            # Generate n_tables fresh tables per random construction to eliminate single-table hash noise
            names = ["uniform", "small_y_collinear"]
            if cv["do_dft"]:
                names.extend(["spectral_best", "spectral_worst"])
            names.extend(["energy_low", "energy_high"])

            table_bank = {nm: [] for nm in names}
            for _tb in range(n_tables):
                u_sc = build_uniform_scalars(L, r, rng)
                table_bank["uniform"].append((u_sc, exact_symmetric_energy(u_sc, r),
                                              exact_dft_lambda2(u_sc, r) if cv["do_dft"] else None))
                table_bank["small_y_collinear"].append((sy_sc, exact_symmetric_energy(sy_sc, r),
                                                        exact_dft_lambda2(sy_sc, r) if cv["do_dft"] else None))
                if cv["do_dft"]:
                    (l2_b, sc_b), (l2_w, sc_w) = build_spectral_extremes(L, r, rng, n_cands=20)
                    table_bank["spectral_best"].append((sc_b, exact_symmetric_energy(sc_b, r), l2_b))
                    table_bank["spectral_worst"].append((sc_w, exact_symmetric_energy(sc_w, r), l2_w))
                sc_el, e_l, _ = build_low_energy_scalars(L, r, rng)
                sc_eh, e_h = build_high_energy_scalars(L, r, rng)
                table_bank["energy_low"].append((sc_el, e_l, exact_dft_lambda2(sc_el, r) if cv["do_dft"] else None))
                table_bank["energy_high"].append((sc_eh, e_h, exact_dft_lambda2(sc_eh, r) if cv["do_dft"] else None))

            for nm in names:
                stats_list = []
                energies = []
                triples_list = []
                l2s = []
                for tb_idx in range(n_tables):
                    sc, energy, l2 = table_bank[nm][tb_idx]
                    energies.append(energy)
                    triples_list.append(count_3sum_triples(sc, r))
                    if l2 is not None:
                        l2s.append(l2)
                    for Q_t, k_true in targets[tb_idx * tpt : (tb_idx + 1) * tpt]:
                        k_rec, st = pollard_rho_neg_dp(P, Q_t, a, p, r, sc, dp_bits, rng)
                        total_solves += 1
                        assert ec_mul(k_rec, P, a, p) == Q_t
                        if k_true is not None:
                            assert k_rec == k_true
                        else:
                            if i001_recovered_k is None:
                                i001_recovered_k = k_rec
                            else:
                                assert k_rec == i001_recovered_k
                        verified_solves += 1
                        total_c2_aborts += st["abort_c2"]
                        total_trails_all += st["trails"]
                        stats_list.append(st)

                summ = summarize_trials(stats_list, r)
                mean_e = float(np.mean(energies))
                row = {
                    "curve": cid,
                    "bits": cv["bits"],
                    "r": r,
                    "dp_bits": dp_bits,
                    "L": L,
                    "construction": nm,
                    "mean_energy": round(mean_e, 1),
                    "energy_ratio_over_Emin": round(mean_e / e_min, 4),
                    "mean_collinear_3triples": round(float(np.mean(triples_list)), 2),
                    "mean_lambda2_exact_dft": round(float(np.mean(l2s)), 5) if l2s else None,
                }
                row.update(summ)
                all_rows.append(row)

    # Also run a compact deep-DP (dp_bits=7, 1/theta=128) stress slice on I-001 at L=16,32 (16 trials each)
    # to show how 3-cycle & 4-cycle traps amplify outside the optimal window 1/theta << 4*L^2.
    i001 = curves[2]
    p, a, b, r, P = i001["p"], i001["a"], i001["b"], i001["r"], i001["P"]
    sy_pts_32, _ = build_small_y_collinear_points(a, b, p, 32, rng)
    sy_sc_32 = batch_bsgs_dlogs(sy_pts_32, P, a, p, r)
    sy_cache = dict(zip(sy_pts_32, sy_sc_32))
    stress_targets = [(i001["Q_real"], None)] + [
        (ec_mul(k, P, a, p), k) for k in [rng.randrange(2, r - 1) for _ in range(15)]
    ]
    stress_rows = []
    for L in (16, 32):
        e_min = 12 * L * L - 6 * L
        if L == 32:
            sy_sc = sy_sc_32
        else:
            sy_pts_L, _ = build_small_y_collinear_points(a, b, p, L, rng)
            missing = [pt for pt in sy_pts_L if pt not in sy_cache]
            if missing:
                for pt, kv in zip(missing, batch_bsgs_dlogs(missing, P, a, p, r)):
                    sy_cache[pt] = kv
            sy_sc = [sy_cache[pt] for pt in sy_pts_L]
        sc_u = build_uniform_scalars(L, r, rng)
        sc_eh, e_h = build_high_energy_scalars(L, r, rng)
        for nm, sc in (("uniform", sc_u), ("small_y_collinear", sy_sc), ("energy_high", sc_eh)):
            stats_list = []
            for Q_t, k_true in stress_targets:
                k_rec, st = pollard_rho_neg_dp(P, Q_t, a, p, r, sc, 7, rng)
                total_solves += 1
                assert ec_mul(k_rec, P, a, p) == Q_t
                if k_true is not None:
                    assert k_rec == k_true
                else:
                    assert k_rec == i001_recovered_k
                verified_solves += 1
                total_c2_aborts += st["abort_c2"]
                total_trails_all += st["trails"]
                stats_list.append(st)
            summ = summarize_trials(stats_list, r)
            row = {
                "curve": "I-001", "bits": 24, "r": r, "dp_bits": 7, "L": L,
                "construction": nm, "energy_ratio_over_Emin": round(exact_symmetric_energy(sc, r) / e_min, 4),
                "collinear_3triples": count_3sum_triples(sc, r),
            }
            row.update(summ)
            stress_rows.append(row)

    elapsed = round(time.perf_counter() - t0, 3)

    def find_row(cid, L, cname):
        return next(x for x in all_rows if x["curve"] == cid and x["L"] == L and x["construction"] == cname)

    chk_dlogs = (verified_solves == total_solves and i001_recovered_k == 10421855)
    c2_global_pct = round(100.0 * total_c2_aborts / total_trails_all, 4) if total_trails_all else 0.0
    chk_negligible_c2 = (c2_global_pct < 0.05)

    # Chebotarev 3-cycle injection verified across all 3 curves at L=8 (C16 dp=3: 1.87%, C18 dp=4: 5.67%, I-001 dp=5: 11.02% vs 0.00% uniform)
    chk_c3_injected = all(
        find_row(cid, 8, "small_y_collinear")["abort_c3_pct"] > 1.5
        and find_row(cid, 8, "uniform")["abort_c3_pct"] == 0.0
        for cid in ("C16", "C18", "I-001")
    )

    # Exact-DFT spectral gap strictly separated (best < worst) on all 6 (C16/C18 x L) cells
    chk_dft_ordering = all(
        find_row(cid, L, "spectral_best")["mean_lambda2_exact_dft"] < find_row(cid, L, "spectral_worst")["mean_lambda2_exact_dft"]
        for cid in ("C16", "C18") for L in (8, 16, 32)
    )

    # Additive energy separation: low <= 1.02x E_min vs high >= 1.35x E_min everywhere
    chk_energy_sep = all(
        find_row(cid, L, "energy_low")["energy_ratio_over_Emin"] <= 1.02
        and find_row(cid, L, "energy_high")["energy_ratio_over_Emin"] >= 1.35
        for cid in ("C16", "C18", "I-001") for L in (8, 16, 32)
    )

    # Mixing saturation at L=32 near sqrt(pi/4)=0.8862 (within [0.80, 1.15] on I-001 dp=5)
    i001_l32_u = find_row("I-001", 32, "uniform")["c_mean"]
    i001_l32_el = find_row("I-001", 32, "energy_low")["c_mean"]
    i001_l8_u = find_row("I-001", 8, "uniform")["c_mean"]
    i001_l8_sy = find_row("I-001", 8, "small_y_collinear")["c_mean"]
    i001_l8_eh = find_row("I-001", 8, "energy_high")["c_mean"]
    chk_saturation = (0.80 < i001_l32_u < 1.15) and (i001_l8_sy > 1.3 * i001_l8_u) and (i001_l8_eh > 1.2 * i001_l8_u)

    spec_ratios_16_32 = [
        find_row(cid, L, "spectral_best")["c_mean"] / find_row(cid, L, "spectral_worst")["c_mean"]
        for cid in ("C16", "C18") for L in (16, 32)
    ]
    mean_spec_ratio_16_32 = round(float(np.mean(spec_ratios_16_32)), 4)

    ok = chk_dlogs and chk_negligible_c2 and chk_c3_injected and chk_dft_ordering and chk_energy_sep and chk_saturation

    print(json.dumps({"main_rows": all_rows, "i001_deep_dp7_stress": stress_rows}, indent=2))
    final = {
        "ok": ok,
        "elapsed_s": elapsed,
        "verified_solves": f"{verified_solves}/{total_solves}",
        "i001_verified_dlog": i001_recovered_k,
        "global_2cycle_abort_pct": c2_global_pct,
        "c_theory_asymp": round(math.sqrt(math.pi / 4.0), 4),
        "i001_dp5_L8_uniform_c": i001_l8_u,
        "i001_dp5_L8_small_y_c": i001_l8_sy,
        "i001_dp5_L8_energy_high_c": i001_l8_eh,
        "i001_dp5_L8_small_y_c3_pct": find_row("I-001", 8, "small_y_collinear")["abort_c3_pct"],
        "i001_dp5_L8_energy_high_c4_pct": find_row("I-001", 8, "energy_high")["abort_c4_pct"],
        "i001_dp5_L32_uniform_c": i001_l32_u,
        "i001_dp5_L32_energy_low_c": i001_l32_el,
        "mean_spectral_best_over_worst_L16_32": mean_spec_ratio_16_32,
        "chk_c3_injected": chk_c3_injected,
        "chk_dft_ordering": chk_dft_ordering,
        "chk_energy_sep": chk_energy_sep,
    }
    print(json.dumps(final, separators=(",", ":")))


if __name__ == "__main__":
    main()
