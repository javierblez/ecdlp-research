#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-1913:
Re-run T-1856 timing cells on a quiet machine (load average < 4.0).
Independently certifies all 60 44/48-bit j=0 G6 curves, verifies all 300 public targets Q,
checks ALL 2,100 / 2,100 recovered scalars directly by [k_rec]P == Q, verifies load1m < 4.0
on every solve, replays all 4 x 1,024-step Python vs Rust traces, and recomputes all 12 cells'
wall-clock s, adds/s, DP-handling share, resident table size, paired det/rand ratios with
30-curve cluster-bootstrap 95% CIs, cpu/wall integrity, and 300-solve repeat-timing dispersion.
"""
import base64
import csv
import hashlib
import io
import json
import lzma
import math
import random
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FREEZE_PATH = HERE / "freeze_t1913.json"
DATA_PATH = HERE / "data_t1913.lzma.b85"
MASK64 = (1 << 64) - 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def ec_add(p: int, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(p: int, k: int, P):
    acc = None; base = P
    while k > 0:
        if k & 1:
            acc = ec_add(p, acc, base)
        base = ec_add(p, base, base)
        k >>= 1
    return acc


class SplitMix64:
    def __init__(self, seed: int):
        self.s = seed & MASK64
    def next_u64(self) -> int:
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64
    def next_mod(self, n: int) -> int:
        lim = MASK64 - (MASK64 % n)
        while True:
            v = self.next_u64()
            if v < lim:
                return v % n


def part_idx(x: int) -> int:
    z = (x * 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & 255


def py_trace_g6(cv: dict, k_true: int, db: int, rand_esc: bool, seed: int, steps: int) -> int:
    W = 16; J = 256
    p, r = cv["p"], cv["r"]
    beta = cv["beta"]; beta2 = (beta * beta) % p
    lam = cv["lam"]; lam2 = (r - 1 - lam) % r
    P = (cv["px"], cv["py"]); Q = ec_mul(p, k_true, P)

    tab_rng = SplitMix64(seed ^ 0x517CC1B727220A95)
    start_rng = SplitMix64(seed ^ 0xA5A5A5A55A5A5A5A)
    esc_rng = SplitMix64(seed ^ 0x123456789ABCDEF0)

    jx, jy, ja, jb = [], [], [], []
    for _ in range(J):
        while True:
            a = 1 + tab_rng.next_mod(r - 1); b = 1 + tab_rng.next_mod(r - 1)
            pt = ec_add(p, ec_mul(p, a, P), ec_mul(p, b, Q))
            if pt is not None:
                jx.append(pt[0]); jy.append(pt[1]); ja.append(a); jb.append(b); break

    def canon(x, y, a, b):
        x1 = (x * beta) % p; x2 = (x * beta2) % p
        if x <= x1 and x <= x2:
            xc, ac, bc = x, a, b
        elif x1 <= x2:
            xc, ac, bc = x1, (a * lam) % r, (b * lam) % r
        else:
            xc, ac, bc = x2, (a * lam2) % r, (b * lam2) % r
        if y & 1:
            yc = 0 if y == 0 else p - y; ac = 0 if ac == 0 else r - ac; bc = 0 if bc == 0 else r - bc
        else:
            yc = y
        return xc, yc, ac, bc

    def spawn(rng):
        while True:
            a = 1 + rng.next_mod(r - 1); b = 1 + rng.next_mod(r - 1)
            pt = ec_add(p, ec_mul(p, a, P), ec_mul(p, b, Q))
            if pt is not None:
                return canon(pt[0], pt[1], a, b)

    wx, wy, wa, wb = [0] * W, [0] * W, [0] * W, [0] * W
    hist = [[MASK64] * 12 for _ in range(W)]; pe_bits = [0] * W; pend_esc = [False] * W; since_dp = [0] * W
    dp_mask = 0 if db == 0 else (1 << db) - 1; cap_limit = max(40 << db, 65536)
    for w in range(W):
        wx[w], wy[w], wa[w], wb[w] = spawn(start_rng); hist[w][0] = wx[w]

    adds = 0; trace_xor = 0
    while adds < steps:
        nx, ny, na, nb = [0] * W, [0] * W, [0] * W, [0] * W
        for w in range(W):
            base = part_idx(wx[w])
            if pend_esc[w]:
                pend_esc[w] = False
                k = (base + 1 + (esc_rng.next_u64() % (J - 1))) & 255 if rand_esc else (base + 1) & 255
            else:
                k = base
            pt = ec_add(p, (wx[w], wy[w]), (jx[k], jy[k]))
            if pt is None:
                nx[w] = MASK64
            else:
                nx[w], ny[w], na[w], nb[w] = canon(pt[0], pt[1], (wa[w] + ja[k]) % r, (wb[w] + jb[k]) % r)
        dp_batch = 0
        for w in range(W):
            if nx[w] != MASK64 and (nx[w] & dp_mask) == 0:
                dp_batch |= 1 << w; since_dp[w] = 0
        for w in range(W):
            adds += 1; xr = nx[w]
            rot = ((trace_xor << 7) | (trace_xor >> 57)) & MASK64
            trace_xor = (rot ^ xr ^ ((adds << 1) & MASK64)) & MASK64
            if xr == MASK64:
                wx[w], wy[w], wa[w], wb[w] = spawn(esc_rng)
                hist[w] = [wx[w]] + [MASK64] * 11; pe_bits[w] = 0; pend_esc[w] = False; since_dp[w] = 0; continue
            wx[w], wy[w], wa[w], wb[w] = xr, ny[w], na[w], nb[w]
            if (dp_batch & (1 << w)) == 0:
                since_dp[w] += 1
            if since_dp[w] >= cap_limit:
                wx[w], wy[w], wa[w], wb[w] = spawn(esc_rng)
                hist[w] = [wx[w]] + [MASK64] * 11; pe_bits[w] = 0; pend_esc[w] = False; since_dp[w] = 0; continue
            h = hist[w]; hit24 = (xr == h[1]) or (xr == h[2]) or (xr == h[3])
            if not rand_esc:
                pe_now = 1 if hit24 else 0
                cyc6 = (xr == h[5]) and (h[0] == h[6]) and (h[1] == h[7]) and (h[2] == h[8]) and (pe_now == ((pe_bits[w] >> 5) & 1))
                cyc8 = (xr == h[7]) and (h[0] == h[8]) and (h[1] == h[9]) and (h[2] == h[10]) and (pe_now == ((pe_bits[w] >> 7) & 1))
                if cyc6 or cyc8:
                    wx[w], wy[w], wa[w], wb[w] = spawn(esc_rng)
                    hist[w] = [wx[w]] + [MASK64] * 11; pe_bits[w] = 0; pend_esc[w] = False; since_dp[w] = 0; continue
                pe_bits[w] = ((pe_bits[w] << 1) | pe_now) & 0xFFFF
                hist[w] = [xr] + h[:11]
            else:
                hist[w] = [xr, h[0], h[1], h[2]] + h[4:]
            if hit24:
                pend_esc[w] = True
    return trace_xor


def cluster_boot_mean_and_ratio(num_c, den_c, rng, n_boot=5000):
    nc = len(num_c)
    rr = rng.randrange
    if den_c is None:
        pt = sum(num_c) / nc
        boots = sorted(sum(num_c[rr(nc)] for _ in range(nc)) / nc for _ in range(n_boot))
    else:
        pt = sum(num_c) / sum(den_c)
        boots = []
        for _ in range(n_boot):
            s1 = s2 = 0.0
            for _ in range(nc):
                k = rr(nc); s1 += num_c[k]; s2 += den_c[k]
            boots.append(s1 / s2)
        boots.sort()
    return pt, [boots[int(0.025 * n_boot)], boots[int(0.975 * n_boot)]]


def main():
    t0 = time.perf_counter()
    freeze_bytes = FREEZE_PATH.read_bytes()
    data_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in freeze_bytes and b"\r" not in data_bytes
    freeze_sha = hashlib.sha256(freeze_bytes).hexdigest()
    data_sha = hashlib.sha256(data_bytes).hexdigest()

    freeze = json.loads(freeze_bytes.decode("utf-8"))
    curves_by_b = {}
    targets_by_b = {}
    for bits in (44, 48):
        cvs = freeze["curves"][str(bits)]
        assert len(cvs) == 30
        seen_p = set()
        curves_by_b[bits] = cvs
        for i, cv in enumerate(cvs):
            p, b, r, beta, lam, px, py = cv["p"], cv["b"], cv["r"], cv["beta"], cv["lam"], cv["px"], cv["py"]
            assert cv["idx"] == i and cv["bits"] == bits and p not in seen_p
            seen_p.add(p)
            assert 0 < (1 << bits) - p < (1 << 16) and p % 3 == 1 and is_prime(p)
            assert r % 3 == 1 and is_prime(r) and abs(p + 1 - r) <= 2 * math.isqrt(p) + 1
            assert beta != 1 and (beta * beta + beta + 1) % p == 0
            assert lam != 1 and (lam * lam + lam + 1) % r == 0
            assert (py * py - px * px * px - b) % p == 0
            assert ec_mul(p, r, (px, py)) is None
            assert ec_mul(p, lam, (px, py)) == ((beta * px) % p, py)
        tmap = {}
        for t in freeze["targets"][str(bits)]:
            ci, ti = t["curve"], t["target"]
            cv = cvs[ci]
            qx, qy = t["qx"], t["qy"]
            assert (qy * qy - qx * qx * qx - cv["b"]) % cv["p"] == 0
            tmap[(ci, ti)] = t
        assert len(tmap) == 150
        targets_by_b[bits] = tmap

    tsv = lzma.decompress(base64.b85decode(data_bytes.strip())).decode("utf-8")
    rows = list(csv.DictReader(io.StringIO(tsv), delimiter="\t"))
    assert len(rows) == 2100

    main_cells = {}
    reps = {}
    k_ver = {}
    loads_all = []
    cw_all = []
    for row in rows:
        tag = row["tag"]; bits = int(row["bits"]); ci = int(row["curve"]); ti = int(row["target"])
        db = int(row["db"]); esc = int(row["esc"]); solved = int(row["solved"])
        k_rec = int(row["k_rec"]); wns = int(row["wall_ns"]); cns = int(row["cpu_ns"])
        ld = float(row["load1m"])
        assert solved == 1 and wns > 0 and cns > 0 and 0.0 <= ld < 4.0, f"Quiet-host or solve failed: {row}"
        loads_all.append(ld); cw_all.append(cns / wns)
        cv = curves_by_b[bits][ci]; t = targets_by_b[bits][(ci, ti)]
        assert 1 <= k_rec < cv["r"] and ec_mul(cv["p"], k_rec, (cv["px"], cv["py"])) == (t["qx"], t["qy"])
        if (bits, ci, ti) in k_ver:
            assert k_ver[(bits, ci, ti)] == k_rec
        else:
            k_ver[(bits, ci, ti)] = k_rec
        if tag == "rep":
            reps.setdefault((bits, ci, db), []).append(wns / 1e9)
        else:
            main_cells.setdefault((bits, db, esc), []).append(row)

    # Replay 4 x 1,024-step traces
    tchecks = freeze["trace_checks"]
    assert len(tchecks) == 4
    for tc in tchecks:
        bits, ci, ti = tc["bits"], tc["curve"], tc["target"]
        got = py_trace_g6(curves_by_b[bits][ci], k_ver[(bits, ci, ti)], tc["db"], tc["esc"] != 0, tc["seed"], tc["steps"])
        assert got == tc["trace_xor"]

    rng = random.Random(1913)
    cells_out = {}
    paired_ratios = {}
    expected_specs = [(44, 4), (44, 8), (44, 14), (48, 4), (48, 8), (48, 16)]
    assert len(main_cells) == 12

    for bits, db in expected_specs:
        # Verify exact 150 paired instances in both det and rand
        d_rows = main_cells[(bits, db, 0)]
        r_rows = main_cells[(bits, db, 1)]
        assert len(d_rows) == 150 and len(r_rows) == 150
        assert set((int(x["curve"]), int(x["target"])) for x in d_rows) == set((int(x["curve"]), int(x["target"])) for x in r_rows)

        for esc, ename, rs in ((0, "det", d_rows), (1, "rand", r_rows)):
            w_by_c = [sum(int(x["wall_ns"]) for x in rs if int(x["curve"]) == ci) / (5 * 1e9) for ci in range(30)]
            mw, mw_ci = cluster_boot_mean_and_ratio(w_by_c, None, rng)
            tot_adds = sum(int(x["adds"]) for x in rs)
            tot_wall = sum(int(x["wall_ns"]) for x in rs)
            rate_Ms = tot_adds / (tot_wall / 1e3)
            dp_pct = 100.0 * sum(int(x["dp_cycles"]) for x in rs) / sum(int(x["tot_cycles"]) for x in rs)
            tbl_mb = sum(int(x["table_bytes"]) for x in rs) / (150 * 1048576.0)
            ent_m = sum(int(x["entries"]) for x in rs) / 150.0
            cw_m = sum(int(x["cpu_ns"]) / int(x["wall_ns"]) for x in rs) / 150.0
            ld_max = max(float(x["load1m"]) for x in rs)
            cells_out[f"b{bits}_DB{db}_{ename}"] = {
                "n": 150,
                "wall_s": round(mw, 4),
                "wall_ci95": [round(mw_ci[0], 4), round(mw_ci[1], 4)],
                "adds_M": round(tot_adds / (150 * 1e6), 3),
                "rate_Ms": round(rate_Ms, 2),
                "dp_pct": round(dp_pct, 2),
                "tbl_MiB": round(tbl_mb, 2),
                "entries": round(ent_m, 1),
                "cpu_wall": round(cw_m, 4),
                "max_load": round(ld_max, 2),
            }

        # Paired det/rand time and adds ratios (30-curve cluster bootstrap)
        dw_c = [sum(int(x["wall_ns"]) for x in d_rows if int(x["curve"]) == ci) for ci in range(30)]
        rw_c = [sum(int(x["wall_ns"]) for x in r_rows if int(x["curve"]) == ci) for ci in range(30)]
        da_c = [sum(int(x["adds"]) for x in d_rows if int(x["curve"]) == ci) for ci in range(30)]
        ra_c = [sum(int(x["adds"]) for x in r_rows if int(x["curve"]) == ci) for ci in range(30)]
        tr_pt, tr_ci = cluster_boot_mean_and_ratio(dw_c, rw_c, rng)
        ar_pt, ar_ci = cluster_boot_mean_and_ratio(da_c, ra_c, rng)
        paired_ratios[f"b{bits}_DB{db}"] = {
            "det_over_rand_wall": round(tr_pt, 4),
            "wall_ci95": [round(tr_ci[0], 4), round(tr_ci[1], 4)],
            "det_over_rand_adds": round(ar_pt, 4),
            "adds_ci95": [round(ar_ci[0], 4), round(ar_ci[1], 4)],
        }

    # Repeat dispersion
    rep_out = {}
    for bits in (44, 48):
        cvs, mms = [], []
        for (b, ci, db), vals in sorted(reps.items()):
            if b != bits: continue
            assert len(vals) == 10
            mu = sum(vals) / 10.0
            sd = (sum((x - mu) ** 2 for x in vals) / 9.0) ** 0.5
            cvs.append(sd / mu); mms.append(max(vals) / min(vals))
        cvs.sort(); mms.sort()
        rep_out[f"b{bits}"] = {
            "series": len(cvs),
            "median_cv_pct": round(100.0 * cvs[len(cvs) // 2], 2),
            "max_cv_pct": round(100.0 * max(cvs), 2),
            "median_max_min": round(mms[len(mms) // 2], 4),
            "max_max_min": round(max(mms), 4),
        }

    loads_all.sort(); cw_all.sort()
    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-1913",
        "freeze_sha256": freeze_sha,
        "data_sha256": data_sha,
        "curves_certified": 60,
        "targets_verified": 300,
        "primary_cells": 12,
        "primary_solves_verified_kP_eq_Q": 1800,
        "repeat_solves_verified_kP_eq_Q": 300,
        "traces_verified_exact": 4,
        "load1m_median": round(loads_all[len(loads_all) // 2], 2),
        "load1m_max": round(max(loads_all), 2),
        "all_loads_below_4": max(loads_all) < 4.0,
        "cpu_over_wall_median": round(cw_all[len(cw_all) // 2], 4),
        "cells": cells_out,
        "paired_det_over_rand": paired_ratios,
        "repeat_dispersion": rep_out,
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
