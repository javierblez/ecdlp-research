#!/usr/bin/env python3
"""Independent exact census for T-10949.

Interval-x and slope-pencil (y/x) rational-map factor bases on six certified
prime-order curves E/F_p: y^2 = x^3 + x + b.

Pure Python standard library.  Deterministic.  Prints a compact JSON object on
the final stdout line prefixed with ECDLP_RESULT_JSON:.
"""

import hashlib
import itertools
import json
import math
import random
import sys
import time

CURVES = [
    # (p, a, b, r, K)
    (2003, 1, 20, 2083, 68),
    (4001, 1, 27, 4019, 95),
    (6007, 1, 38, 6073, 116),
    (8009, 1, 77, 7919, 133),
    (10007, 1, 28, 9851, 148),
    (15013, 1, 35, 15073, 184),
]
N_CONTROLS = 50
SEED_TAG = "T-10949-v1"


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


def tonelli_shanks(n, p):
    """Square root of n mod odd prime p, or None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # factor p - 1 = q * 2^s
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def build_curve(p, a, b):
    """Return (points_by_x, xs). points_by_x[x] = canonical y (min(y,p-y))."""
    ymap = {}
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if f == 0:
            y = 0
            ymap[x] = y
        else:
            y = tonelli_shanks(f, p)
            if y is not None:
                ymap[x] = min(y, p - y)
    return ymap, sorted(ymap.keys())


def build_invs(p):
    inv = [0] * p
    if p > 1:
        inv[1] = 1
    for i in range(2, p):
        inv[i] = (p - (p // i) * inv[p % i] % p) % p
    return inv


def point_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(k, P, p, a):
    k %= (p + 1)  # not exact order; use r below instead in calls
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, p, a)
        Q = point_add(Q, Q, p, a)
        k >>= 1
    return R


def scalar_mul_order(k, P, p, a, r):
    k %= r
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, p, a)
        Q = point_add(Q, Q, p, a)
        k >>= 1
    return R


def bsgs_logs(Pbase, targets, p, a, r, order_targets):
    """Baby-step giant-step logs of targets wrt Pbase of prime order r."""
    n = math.isqrt(r) + 1
    table = {None: 0}
    cur = None
    for j in range(n):
        if j > 0:
            table[cur] = j
        cur = point_add(cur, Pbase, p, a)
    factor = scalar_mul_order(-n, Pbase, p, a, r)
    logs = []
    for Q in targets:
        cur = Q
        found = None
        for i in range(n + 1):
            if cur in table:
                found = (i * n + table[cur]) % r
                break
            cur = point_add(cur, factor, p, a)
        if found is None:
            raise RuntimeError("BSGS failed")
        logs.append(found)
    return logs


def select_interval_x(all_x, K):
    return sorted(all_x[:K])


def select_slope_pencil(all_x, ymap, p, K):
    inv = build_invs(p)
    scored = []
    for x in all_x:
        if x == 0:
            continue
        y = ymap[x]
        s = (y * inv[x]) % p
        ms = min(s, (p - s) % p)
        scored.append((ms, x))
    scored.sort(key=lambda t: (t[0], t[1]))
    chosen = [x for _, x in scored[:K]]
    return sorted(chosen)


def control_fb(all_x, p, a, b, r, K, c):
    seed_material = f"{SEED_TAG}|p={p}|a={a}|b={b}|r={r}|K={K}|control={c}".encode()
    seed = int.from_bytes(hashlib.sha256(seed_material).digest(), "big")
    rng = random.Random(seed)
    return sorted(rng.sample(all_x, K))


def count_relations(xs, ymap, p, inv):
    """Count collinear x-triples in the negation-closed factor base.

    Enumerates each unordered x-pair (i<j) and the two relative sign choices
    for P_j (P_i normalized to +).  Each collinear x-triple is found exactly
    3 times (once per pair), and the unique sorted triple set verifies this.
    """
    K = len(xs)
    idx = {x: i for i, x in enumerate(xs)}
    ys = [ymap[x] for x in xs]
    hits = 0
    triples = set()
    for i in range(K):
        xi = xs[i]
        yi = ys[i]
        for j in range(i + 1, K):
            xj = xs[j]
            yj = ys[j]
            dx = (xj - xi) % p
            invdx = inv[dx]
            # s = +1
            m = ((yj - yi) % p) * invdx % p
            xr = (m * m - xi - xj) % p
            k = idx.get(xr)
            if k is not None and k != i and k != j:
                hits += 1
                triples.add(tuple(sorted((i, j, k))))
            # s = -1
            m = (((-yj - yi) % p) * invdx) % p
            xr = (m * m - xi - xj) % p
            k = idx.get(xr)
            if k is not None and k != i and k != j:
                hits += 1
                triples.add(tuple(sorted((i, j, k))))
    assert hits % 3 == 0, (hits, len(triples))
    assert hits == 3 * len(triples), (hits, len(triples))
    return len(triples), hits, triples


def count_relations_via_logs(xs, logs, r):
    """Independent count using discrete logs: d_i + s*d_j + e*d_k = 0 mod r.

    Fixes the sign of the i-th point to +1 and enumerates every x-pair
    (i<j) and relative sign s in {+1,-1}.  Returns (M, hits, triples).
    """
    K = len(xs)
    dmap = {}
    for i, d in enumerate(logs):
        dmap[d] = i
    hits = 0
    triples = set()
    for i in range(K):
        di = logs[i]
        for j in range(i + 1, K):
            dj = logs[j]
            for s in (1, -1):
                target = (-(di + s * dj)) % r
                k = dmap.get(target)
                if k is None:
                    k = dmap.get((-target) % r)
                if k is not None and k != i and k != j:
                    hits += 1
                    triples.add(tuple(sorted((i, j, k))))
    assert hits == 3 * len(triples), (hits, len(triples))
    return len(triples), hits, triples


def find_row_signs_logs(triple, logs, r):
    i, j, k = triple
    found = []
    for ej in (1, -1):
        for ek in (1, -1):
            if (logs[i] + ej * logs[j] + ek * logs[k]) % r == 0:
                found.append((ej, ek))
    assert len(found) == 1, (triple, found)
    return found[0]


def find_row_signs(triple, xs, ymap, p, a):
    i, j, k = triple
    Pi = (xs[i], ymap[xs[i]])
    Pj = (xs[j], ymap[xs[j]])
    Pk = (xs[k], ymap[xs[k]])
    found = []
    for ej in (1, -1):
        Qj = Pj if ej == 1 else (Pj[0], (-Pj[1]) % p)
        for ek in (1, -1):
            Qk = Pk if ek == 1 else (Pk[0], (-Pk[1]) % p)
            S = point_add(point_add(Pi, Qj, p, a), Qk, p, a)
            if S is None:
                found.append((ej, ek))
    assert len(found) == 1, (triple, found)
    return found[0]


def rref_nullspace(rows, K, r):
    """RREF over F_r. Returns (rank, pivots, null_basis)."""
    A = [row[:] for row in rows]
    m = len(A)
    pivots = []
    row = 0
    for col in range(K):
        piv = None
        for rr in range(row, m):
            if A[rr][col] % r != 0:
                piv = rr
                break
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        invp = pow(A[row][col] % r, r - 2, r)
        A[row] = [(v * invp) % r for v in A[row]]
        for rr in range(m):
            if rr != row and A[rr][col] % r != 0:
                fac = A[rr][col] % r
                Ar = A[rr]
                Arw = A[row]
                for cc in range(K):
                    Ar[cc] = (Ar[cc] - fac * Arw[cc]) % r
        pivots.append(col)
        row += 1
        if row == m:
            break
    rank = len(pivots)
    pivot_set = set(pivots)
    free_cols = [c for c in range(K) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        v = [0] * K
        v[fc] = 1
        for rr, pc in enumerate(pivots):
            v[pc] = (-A[rr][fc]) % r
        basis.append(v)
    return rank, pivots, basis, A


def percentile(sorted_vals, q):
    """Linear-interpolation percentile (q in [0,100]); numpy 'linear' style."""
    n = len(sorted_vals)
    if n == 1:
        return float(sorted_vals[0])
    pos = (n - 1) * q / 100.0
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(sorted_vals[lo])
    frac = pos - lo
    return sorted_vals[lo] * (1 - frac) + sorted_vals[hi] * frac


def mean(vals):
    return sum(vals) / len(vals)


def std_sample(vals):
    if len(vals) < 2:
        return 0.0
    mu = mean(vals)
    return math.sqrt(sum((v - mu) ** 2 for v in vals) / (len(vals) - 1))


def main():
    t0 = time.time()
    report = {"curves": [], "checks": {}}
    fail_reasons = []

    for ci, (p, a, b, r, K) in enumerate(CURVES):
        t_curve = time.time()
        disc = (4 * a * a * a + 27 * b * b) % p
        if disc == 0:
            fail_reasons.append(f"curve{ci+1}: singular")
        ymap, all_x = build_curve(p, a, b)
        # |E(F_p)| = 1 (O) + 2 * number of x with a y-pair
        point_count = 1 + sum(2 if y != 0 else 1 for y in ymap.values())
        r_expected = r
        K_expected = int(math.floor(1.5 * math.sqrt(r)))
        if point_count != r_expected:
            fail_reasons.append(f"curve{ci+1}: point count {point_count} != {r}")
        if not is_prime(r):
            fail_reasons.append(f"curve{ci+1}: r not prime")
        if r == p:
            fail_reasons.append(f"curve{ci+1}: anomalous")
        if K != K_expected:
            fail_reasons.append(f"curve{ci+1}: K {K} != floor(1.5sqrt(r)) {K_expected}")

        inv = build_invs(p)

        Fx = select_interval_x(all_x, K)
        Fyx = select_slope_pencil(all_x, ymap, p, K)
        assert len(set(Fx)) == K and len(set(Fyx)) == K

        mu = 4.0 * math.comb(K, 3) / (r - 1)
        sigma = math.sqrt(mu)

        M_fx, hits_fx, triples_fx = count_relations(Fx, ymap, p, inv)
        M_fyx, hits_fyx, triples_fyx = count_relations(Fyx, ymap, p, inv)

        z_fx = (M_fx - mu) / sigma
        z_fyx = (M_fyx - mu) / sigma

        # Rank / kernel checks for structured bases, with independent log recount
        def rank_kernel_logs(F, triples):
            targets = [(x, ymap[x]) for x in F]
            P1 = targets[0]
            logs_true = bsgs_logs(P1, targets, p, a, r, None)
            # Independent recount from discrete logs (no chord formula).
            M_log, hits_log, triples_log = count_relations_via_logs(F, logs_true, r)
            assert M_log == len(triples) and triples_log == set(triples), (
                M_log, len(triples), len(triples_log), len(set(triples)))
            rows = []
            used = [0] * K
            for tr in sorted(triples):
                i, j, k = tr
                ej, ek = find_row_signs(tr, F, ymap, p, a)
                ej2, ek2 = find_row_signs_logs(tr, logs_true, r)
                assert (ej, ek) == (ej2, ek2), (tr, (ej, ek), (ej2, ek2))
                row = [0] * K
                row[i] = 1 % r
                row[j] = ej % r
                row[k] = ek % r
                rows.append(row)
                used[i] += 1
                used[j] += 1
                used[k] += 1
            rank, pivots, basis, _ = rref_nullspace(rows, K, r)
            isolated = [(idx, F[idx]) for idx, u in enumerate(used) if u == 0]
            info = {"M": len(rows), "rank": rank, "nullity": len(basis),
                    "isolated_columns": isolated,
                    "log_recount_matches": True,
                    "kernel_recovers_logs": False, "bsgs_match": False,
                    "scalar_mul_ok": False, "scalar_mul_exact": False}
            if len(basis) == 1:
                v = basis[0]
                if v[0] % r != 0:
                    invv0 = pow(v[0], r - 2, r)
                    d = [(vv * invv0) % r for vv in v]
                    ok_sign = True
                    ok_exact = True
                    for j in range(K):
                        Pj = targets[j]
                        R = scalar_mul_order(d[j], P1, p, a, r)
                        if R == Pj:
                            pass
                        elif R is not None and R[0] == Pj[0] and (R[1] + Pj[1]) % p == 0:
                            ok_sign = True
                            ok_exact = False
                        else:
                            ok_sign = False
                            ok_exact = False
                    info["kernel_recovers_logs"] = ok_exact
                    info["scalar_mul_ok"] = ok_sign
                    info["scalar_mul_exact"] = ok_exact
                    info["bsgs_match"] = (d == logs_true)
                    info["d_first"] = d[0]
            return info

        info_fx = rank_kernel_logs(Fx, triples_fx)
        info_fyx = rank_kernel_logs(Fyx, triples_fyx)

        if not (info_fx["rank"] == K - 1 and info_fx["scalar_mul_ok"] and info_fx["bsgs_match"]):
            fail_reasons.append(f"curve{ci+1}: Fx rank/kernel failure {info_fx}")
        if not (info_fyx["rank"] == K - 1 and info_fyx["scalar_mul_ok"] and info_fyx["bsgs_match"]):
            fail_reasons.append(f"curve{ci+1}: Fyx rank/kernel failure {info_fyx}")

        # Sensitivity of Fyx to boundary ties in min(y/x, -y/x)
        scored = []
        for x in all_x:
            if x == 0:
                continue
            s = (ymap[x] * inv[x]) % p
            scored.append((min(s, (p - s) % p), x))
        scored.sort(key=lambda t: (t[0], t[1]))
        bval = scored[K - 1][0]
        before = [x for ms, x in scored if ms < bval]
        tie = [(ms, x) for ms, x in scored if ms == bval]
        need = K - len(before)
        tie_sensitivity = None
        if len(tie) > need:
            variants = []
            for combo in itertools.combinations(range(len(tie)), need):
                chosen = before + [tie[idx][1] for idx in combo]
                Fv = sorted(chosen)
                Mv, _, trv = count_relations(Fv, ymap, p, inv)
                rowsv = []
                for tr in sorted(trv):
                    ii, jj, kk = tr
                    ej, ek = find_row_signs(tr, Fv, ymap, p, a)
                    rv = [0] * K
                    rv[ii] = 1 % r
                    rv[jj] = ej % r
                    rv[kk] = ek % r
                    rowsv.append(rv)
                rankv, _, _, _ = rref_nullspace(rowsv, K, r)
                variants.append({
                    "tie_choice_x": [tie[idx][1] for idx in combo],
                    "M": Mv, "z": (Mv - mu) / sigma, "rank": rankv,
                })
            tie_sensitivity = {
                "boundary_min_slope": bval,
                "tie_group_x": [x for _, x in tie],
                "selected_from_tie": need,
                "canonical_choice": "smallest x values",
                "variants": variants,
            }

        # 50 deterministic random controls
        ctrl_M = []
        ctrl_z = []
        for c in range(1, N_CONTROLS + 1):
            Fc = control_fb(all_x, p, a, b, r, K, c)
            Mc, hitsc, triplesc = count_relations(Fc, ymap, p, inv)
            ctrl_M.append(Mc)
            ctrl_z.append((Mc - mu) / sigma)
        ctrl_z_sorted = sorted(ctrl_z)
        ctrl_M_sorted = sorted(ctrl_M)
        p5_z = percentile(ctrl_z_sorted, 5)
        p95_z = percentile(ctrl_z_sorted, 95)
        p5_M = percentile(ctrl_M_sorted, 5)
        p95_M = percentile(ctrl_M_sorted, 95)

        rec = {
            "index": ci + 1,
            "p": p, "a": a, "b": b, "r": r, "K": K,
            "discriminant_nonzero": disc != 0,
            "point_count": point_count,
            "r_prime": is_prime(r),
            "non_anomalous": r != p,
            "num_x_coords": len(all_x),
            "mu": mu, "sigma": sigma,
            "Fx": {"M": M_fx, "pair_hits": hits_fx, "z": z_fx,
                   "rank": info_fx["rank"], "nullity": info_fx["nullity"],
                   "isolated_columns": info_fx["isolated_columns"],
                   "log_recount_matches": info_fx["log_recount_matches"],
                   "kernel_recovers_logs": info_fx["kernel_recovers_logs"],
                   "scalar_mul_plus_minus_ok": info_fx["scalar_mul_ok"],
                   "scalar_mul_exact": info_fx["scalar_mul_exact"],
                   "bsgs_match": info_fx["bsgs_match"]},
            "Fyx": {"M": M_fyx, "pair_hits": hits_fyx, "z": z_fyx,
                    "rank": info_fyx["rank"], "nullity": info_fyx["nullity"],
                    "isolated_columns": info_fyx["isolated_columns"],
                    "log_recount_matches": info_fyx["log_recount_matches"],
                    "kernel_recovers_logs": info_fyx["kernel_recovers_logs"],
                    "scalar_mul_plus_minus_ok": info_fyx["scalar_mul_ok"],
                    "scalar_mul_exact": info_fyx["scalar_mul_exact"],
                    "bsgs_match": info_fyx["bsgs_match"]},
            "tie_sensitivity": tie_sensitivity,
            "controls": {
                "n": N_CONTROLS,
                "mean_M": mean(ctrl_M),
                "std_M_sample": std_sample(ctrl_M),
                "mean_z": mean(ctrl_z),
                "std_z_sample": std_sample(ctrl_z),
                "p5_M": p5_M, "p95_M": p95_M,
                "p5_z": p5_z, "p95_z": p95_z,
                "min_z": min(ctrl_z), "max_z": max(ctrl_z),
                "control_M": ctrl_M,
                "control_z": ctrl_z,
                "Fx_z_within_p5_p95": (p5_z <= z_fx <= p95_z),
                "Fyx_z_within_p5_p95": (p5_z <= z_fyx <= p95_z),
            },
        }
        report["curves"].append(rec)
        print(f"curve {ci+1}: p={p} r={r} K={K} mu={mu:.3f} "
              f"Fx M={M_fx} z={z_fx:+.3f} rank={info_fx['rank']} | "
              f"Fyx M={M_fyx} z={z_fyx:+.3f} rank={info_fyx['rank']} | "
              f"ctrl mean_z={mean(ctrl_z):+.3f} p5={p5_z:+.3f} p95={p95_z:+.3f} "
              f"({time.time()-t_curve:.1f}s)", flush=True)

    curves = report["curves"]
    zbar_fx = mean([c["Fx"]["z"] for c in curves])
    zbar_fyx = mean([c["Fyx"]["z"] for c in curves])

    # pooled control means by synchronized control index
    pooled_ctrl_z = []
    for cidx in range(N_CONTROLS):
        pooled_ctrl_z.append(mean([cv["controls"]["control_z"][cidx] for cv in curves]))
    pooled_ctrl_z_sorted = sorted(pooled_ctrl_z)
    pooled_p5 = percentile(pooled_ctrl_z_sorted, 5)
    pooled_p95 = percentile(pooled_ctrl_z_sorted, 95)
    pooled_ctrl_mean = mean(pooled_ctrl_z)
    pooled_ctrl_std = std_sample(pooled_ctrl_z)
    # all 300 control z scores
    all_ctrl_z = sorted([z for c in curves for z in c["controls"]["control_z"]])
    all_p5 = percentile(all_ctrl_z, 5)
    all_p95 = percentile(all_ctrl_z, 95)

    per_curve_fx_z = [c["Fx"]["z"] for c in curves]
    per_curve_fyx_z = [c["Fyx"]["z"] for c in curves]

    # thresholds
    cond1 = all(abs(z) <= 3.0 for z in per_curve_fx_z) and all(abs(z) <= 3.0 for z in per_curve_fyx_z)
    cond2_abs = abs(zbar_fx) <= 1.25 and abs(zbar_fyx) <= 1.25
    cond2_percentile_pooled = (pooled_p5 <= zbar_fx <= pooled_p95 and pooled_p5 <= zbar_fyx <= pooled_p95)
    cond2_percentile_percurve_all = all(
        c["controls"]["p5_z"] <= c["Fx"]["z"] <= c["controls"]["p95_z"] and
        c["controls"]["p5_z"] <= c["Fyx"]["z"] <= c["controls"]["p95_z"]
        for c in curves
    )
    cond2_percentile_all300 = (all_p5 <= zbar_fx <= all_p95 and all_p5 <= zbar_fyx <= all_p95)
    cond3 = all(
        c["Fx"]["rank"] == c["K"] - 1 and c["Fyx"]["rank"] == c["K"] - 1 and
        c["Fx"]["kernel_recovers_logs"] and c["Fyx"]["kernel_recovers_logs"]
        for c in curves
    )

    if not cond1:
        fail_reasons.append("threshold |z|<=3.0 failed on at least one structured base")
    if not cond2_abs:
        fail_reasons.append("pooled |zbar|<=1.25 failed")
    if not cond3:
        fail_reasons.append("exact rank K-1 / kernel log recovery failed")

    # Verdict uses the three explicitly stated main thresholds.
    # The percentile clause is additionally reported under every natural reading.
    hypothesis_supported = cond1 and cond2_abs and cond3

    report["summary"] = {
        "zbar_Fx": zbar_fx,
        "zbar_Fyx": zbar_fyx,
        "max_abs_z_structured": max(abs(z) for z in per_curve_fx_z + per_curve_fyx_z),
        "pooled_control_mean_z": pooled_ctrl_mean,
        "pooled_control_std_z_sample": pooled_ctrl_std,
        "pooled_control_p5_z": pooled_p5,
        "pooled_control_p95_z": pooled_p95,
        "all_300_controls_p5_z": all_p5,
        "all_300_controls_p95_z": all_p95,
        "cond1_all_abs_z_le_3": cond1,
        "cond2_abs_zbar_le_1_25": cond2_abs,
        "cond2_percentile_pooled_controls": cond2_percentile_pooled,
        "cond2_percentile_per_curve_all_cells": cond2_percentile_percurve_all,
        "cond2_percentile_all_300_controls": cond2_percentile_all300,
        "cond3_rank_K_minus_1_and_kernel_logs": cond3,
        "hypothesis_supported_main_thresholds": hypothesis_supported,
        "fail_reasons": fail_reasons,
    }
    report["runtime_seconds"] = round(time.time() - t0, 3)

    out = {
        "ok": True,
        "task": "T-10949",
        "zbar_Fx": round(zbar_fx, 6),
        "zbar_Fyx": round(zbar_fyx, 6),
        "max_abs_z_structured": round(report["summary"]["max_abs_z_structured"], 6),
        "cond1": cond1,
        "cond2_abs": cond2_abs,
        "cond3": cond3,
        "hypothesis_supported": hypothesis_supported,
        "fail_count": len(fail_reasons),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if "--save" in sys.argv:
        with open("results_t10949.json", "w") as fh:
            json.dump(report, fh, indent=2)
    return 0


if __name__ == "__main__":
    sys.exit(main())
