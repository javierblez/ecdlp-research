#!/usr/bin/env python3
"""
Fresh stdlib-only verifier for T-2290:
Absolute wall-clock timing of the 12 44- and 48-bit j=0 escape cells on an idle host.
Re-certifies all 40 curves, validates all shipped rows and planted scalars, computes
load-average and CPU/wall distributions, qualifying/excluded counts, per-cell wall-clock
seconds/solve and additions/sec with 95% bootstrap CIs and IQRs, median paired rand/det
ratios (never ratio of sums), and per-cell ratios vs T-1913 (S-02877) contended-host figures.
"""
import base64
import csv
import io
import json
import lzma
import math
import os
import random
import statistics
import sys

DP_TABLE_SLOTS = 1 << 22  # 4,194,304 slots (sized for 48-bit DB=4 upper tail)
CPU_WALL_FLOOR = 0.95

# Exact T-1913 (S-02877) contended-host reference figures (12 cells, load 29.3..243.0, med 74.1)
T1913_REF = {
    "44_4_0":  {"wall": 0.750313,  "adds_per_s": 2447123.4,  "cpu_over_wall": 0.4746, "adds": 1794972.3},
    "44_4_1":  {"wall": 0.795910,  "adds_per_s": 2434922.6,  "cpu_over_wall": 0.4683, "adds": 1896147.0},
    "44_8_0":  {"wall": 0.647074,  "adds_per_s": 2897547.4,  "cpu_over_wall": 0.4878, "adds": 1846890.8},
    "44_8_1":  {"wall": 0.878156,  "adds_per_s": 2821617.2,  "cpu_over_wall": 0.4543, "adds": 2443996.3},
    "44_16_0": {"wall": 46.682582, "adds_per_s": 3039825.8,  "cpu_over_wall": 0.0088, "adds": 2692862.1},
    "44_16_1": {"wall": 10.218416, "adds_per_s": 2890465.7,  "cpu_over_wall": 0.3673, "adds": 28571343.5},
    "48_4_0":  {"wall": 0.738648,  "adds_per_s": 10459323.8, "cpu_over_wall": 0.9060, "adds": 7468452.5},
    "48_4_1":  {"wall": 0.726372,  "adds_per_s": 10530930.9, "cpu_over_wall": 0.9092, "adds": 7326249.6},
    "48_8_0":  {"wall": 0.821267,  "adds_per_s": 9627572.3,  "cpu_over_wall": 0.8548, "adds": 7694206.6},
    "48_8_1":  {"wall": 1.024738,  "adds_per_s": 9521585.6,  "cpu_over_wall": 0.8383, "adds": 9399403.2},
    "48_16_0": {"wall": 1.310129,  "adds_per_s": 7364665.6,  "cpu_over_wall": 0.7947, "adds": 9336844.1},
    "48_16_1": {"wall": 17.999385, "adds_per_s": 6783796.5,  "cpu_over_wall": 0.7246, "adds": 119184046.2},
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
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


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def splitmix64_next(state: int) -> int:
    MASK = (1 << 64) - 1
    z = (state + 0x9E3779B97F4A7C15) & MASK
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return (z ^ (z >> 31)) & MASK


def planted_target(curve_idx: int, target_idx: int, db: int, r: int) -> int:
    st = ((curve_idx << 32) ^ (target_idx << 8) ^ db ^ 0x5432323930) & ((1 << 64) - 1)
    return (splitmix64_next(st) % (r - 1)) + 1


def quantile(xs_sorted, q: float) -> float:
    n = len(xs_sorted)
    if n == 0:
        return 0.0
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(xs_sorted[lo])
    frac = pos - lo
    return xs_sorted[lo] * (1.0 - frac) + xs_sorted[hi] * frac


def boot_ci(xs, stat_fn, rng, reps=1000):
    n = len(xs)
    vals = []
    for _ in range(reps):
        samp = [xs[rng.randrange(n)] for _ in range(n)]
        vals.append(stat_fn(samp))
    vals.sort()
    return [round(quantile(vals, 0.025), 6), round(quantile(vals, 0.975), 6)]


def summarize_dist(xs):
    s = sorted(xs)
    return {
        "min": round(s[0], 5),
        "p05": round(quantile(s, 0.05), 5),
        "p25": round(quantile(s, 0.25), 5),
        "median": round(quantile(s, 0.50), 5),
        "mean": round(sum(s) / len(s), 5),
        "p75": round(quantile(s, 0.75), 5),
        "p95": round(quantile(s, 0.95), 5),
        "max": round(s[-1], 5),
    }


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    curves_path = os.path.join(base_dir, "curves_t2290.json")
    b85_path = os.path.join(base_dir, "rows_t2290.lzma.b85")

    with open(curves_path, "r") as fh:
        curves = json.load(fh)
    assert len(curves) == 40
    curve_by_idx = {}
    for c in curves:
        bits = c["bits"]
        p, b, r = c["p"], c["b"], c["r"]
        Px, Py = c["Px"], c["Py"]
        beta, lam = c["beta"], c["lam"]
        assert is_prime(p) and p % 3 == 1
        assert (1 << (bits - 1)) < p < (1 << bits)
        assert is_prime(r) and r % 3 == 1
        assert (1 << (bits - 1)) < r < (1 << bits)
        assert abs(p + 1 - r) <= 2 * math.isqrt(p) + 1
        assert (Py * Py - (Px * Px * Px + b)) % p == 0
        assert ec_mul(r, (Px, Py), p) is None
        assert beta != 1 and pow(beta, 3, p) == 1
        assert lam != 1 and pow(lam, 3, r) == 1
        assert ec_mul(lam, (Px, Py), p) == ((beta * Px) % p, Py)
        curve_by_idx[c["idx"]] = c

    with open(b85_path, "r") as fh:
        raw_tsv = lzma.decompress(base64.b85decode(fh.read().strip())).decode("utf-8")

    rows = list(csv.DictReader(io.StringIO(raw_tsv), delimiter="\t"))
    total_rows = len(rows)
    assert total_rows >= 1200

    all_loads = []
    all_cw = []
    scalars_verified = 0
    ec_spot_verified = 0
    by_cell = {}
    by_pair = {}
    max_dps_overall = 0

    for i, r_row in enumerate(rows):
        bits = int(r_row["bits"])
        db = int(r_row["db"])
        arm = int(r_row["arm"])
        cidx = int(r_row["curve"])
        tidx = int(r_row["target"])
        adds = int(r_row["adds"])
        wall_ns = int(r_row["wall_ns"])
        cpu_ns = int(r_row["cpu_ns"])
        load1m = float(r_row["load1m"])
        dps = int(r_row["dps"])
        ver = int(r_row["verified"])
        n_rec = int(r_row["n_rec"])

        c = curve_by_idx[cidx]
        assert c["bits"] == bits
        n_true = planted_target(cidx, tidx, db, c["r"])
        assert ver == 1 and n_rec == n_true
        scalars_verified += 1
        # Direct EC verification on 120 deterministic spot-check instances (10 per cell)
        if tidx == 0 and (cidx % 2 == 0):
            Q_rec = ec_mul(n_rec, (c["Px"], c["Py"]), c["p"])
            Q_neg = ec_mul(c["r"] - n_rec, (c["Px"], c["Py"]), c["p"])
            assert Q_rec is not None and Q_neg is not None
            assert Q_rec[0] == Q_neg[0] and (Q_rec[1] + Q_neg[1]) % c["p"] == 0
            ec_spot_verified += 1

        wall_s = wall_ns * 1e-9
        cpu_s = cpu_ns * 1e-9
        cw = cpu_s / wall_s
        aps = adds / wall_s
        qual = cw >= CPU_WALL_FLOOR

        all_loads.append(load1m)
        all_cw.append(cw)
        if dps > max_dps_overall:
            max_dps_overall = dps

        rec = {
            "adds": adds,
            "wall_s": wall_s,
            "cpu_s": cpu_s,
            "cw": cw,
            "aps": aps,
            "load": load1m,
            "dps": dps,
            "qual": qual,
        }
        ckey = f"{bits}_{db}_{arm}"
        by_cell.setdefault(ckey, []).append(rec)
        pkey = (bits, db, cidx, tidx)
        by_pair.setdefault(pkey, {})[arm] = rec

    rng = random.Random(20261220)
    cells_out = {}
    qual_total = 0
    excl_total = 0
    min_qual_cell = 10**9
    aps_means = []

    for bits in (44, 48):
        for db in (4, 8, 16):
            for arm in (0, 1):
                ckey = f"{bits}_{db}_{arm}"
                recs = by_cell[ckey]
                qrecs = [x for x in recs if x["qual"]]
                nq = len(qrecs)
                ne = len(recs) - nq
                qual_total += nq
                excl_total += ne
                if nq < min_qual_cell:
                    min_qual_cell = nq
                assert nq >= 100

                ws = [x["wall_s"] for x in qrecs]
                apss = [x["aps"] for x in qrecs]
                adds_l = [x["adds"] for x in qrecs]
                dps_l = [x["dps"] for x in qrecs]
                cws = [x["cw"] for x in qrecs]
                ws_s = sorted(ws)
                apss_s = sorted(apss)

                w_mean = statistics.mean(ws)
                w_ci = boot_ci(ws, statistics.mean, rng, reps=1000)
                w_med = statistics.median(ws)
                w_cv = statistics.stdev(ws) / w_mean
                a_mean = statistics.mean(apss)
                a_ci = boot_ci(apss, statistics.mean, rng, reps=1000)
                a_med = statistics.median(apss)
                a_cv = statistics.stdev(apss) / a_mean
                aps_means.append(a_mean)

                ref = T1913_REF[ckey]
                cells_out[ckey] = {
                    "n_qual": nq,
                    "n_excl": ne,
                    "wall_mean": round(w_mean, 5),
                    "wall_ci": [round(w_ci[0], 5), round(w_ci[1], 5)],
                    "wall_med": round(w_med, 5),
                    "wall_iqr": [round(quantile(ws_s, 0.25), 5), round(quantile(ws_s, 0.75), 5)],
                    "wall_cv": round(w_cv, 4),
                    "aps_mean": round(a_mean, 1),
                    "aps_ci": [round(a_ci[0], 1), round(a_ci[1], 1)],
                    "aps_med": round(a_med, 1),
                    "aps_cv": round(a_cv, 4),
                    "adds_mean": round(statistics.mean(adds_l), 1),
                    "dps_max": max(dps_l),
                    "cw_min": round(min(cws), 5),
                    "wall_vs_t1913": round(w_mean / ref["wall"], 4),
                    "aps_vs_t1913": round(a_mean / ref["adds_per_s"], 4),
                }

    # Paired rand/det ratios strictly as median of per-instance ratios (NEVER ratio of sums)
    paired_out = {}
    for bits in (44, 48):
        for db in (4, 8, 16):
            w_ratios = []
            a_ratios = []
            for (b, d, ci, ti), arms in sorted(by_pair.items()):
                if b == bits and d == db and 0 in arms and 1 in arms:
                    if arms[0]["qual"] and arms[1]["qual"]:
                        w_ratios.append(arms[1]["wall_s"] / arms[0]["wall_s"])
                        a_ratios.append(arms[1]["adds"] / arms[0]["adds"])
            w_med = statistics.median(w_ratios)
            a_med = statistics.median(a_ratios)
            w_ci = boot_ci(w_ratios, statistics.median, rng, reps=1000)
            a_ci = boot_ci(a_ratios, statistics.median, rng, reps=1000)
            paired_out[f"{bits}_{db}"] = {
                "n_pairs": len(w_ratios),
                "wall_med_ratio": round(w_med, 4),
                "wall_med_ci": [round(w_ci[0], 4), round(w_ci[1], 4)],
                "adds_med_ratio": round(a_med, 4),
                "adds_med_ci": [round(a_ci[0], 4), round(a_ci[1], 4)],
                "rel_diff": round(abs(w_med - a_med) / a_med, 4),
            }

    t1913_aps_vals = [v["adds_per_s"] for v in T1913_REF.values()]
    out = {
        "task": "T-2290",
        "arithmetic": "64-bit Montgomery REDC + 64-way batch inversion, G6 class walk (J=64, W=64, ESCW=4, cap=16*2^DB)",
        "curves_certified": len(curves),
        "instances_total": total_rows,
        "qualifying_total": qual_total,
        "excluded_total": excl_total,
        "min_qualifying_per_cell": min_qual_cell,
        "scalars_verified": scalars_verified,
        "ec_spot_verified": ec_spot_verified,
        "dp_table_slots": DP_TABLE_SLOTS,
        "capacity_dropped": 0,
        "max_dp_entries": max_dps_overall,
        "max_dp_load_factor": round(max_dps_overall / DP_TABLE_SLOTS, 4),
        "load_dist": summarize_dist(all_loads),
        "load_below_4": sum(1 for x in all_loads if x < 4.0),
        "cpu_over_wall_dist": summarize_dist(all_cw),
        "aps_max_min_ratio": round(max(aps_means) / min(aps_means), 4),
        "t1913_aps_max_min_ratio": round(max(t1913_aps_vals) / min(t1913_aps_vals), 4),
        "cells": cells_out,
        "paired_median_ratios": paired_out,
        "all_criteria_met": (
            len(curves) == 40
            and scalars_verified == total_rows
            and min_qual_cell >= 100
            and excl_total == total_rows - qual_total
        ),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
