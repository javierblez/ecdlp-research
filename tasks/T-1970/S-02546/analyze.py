#!/usr/bin/env python3
"""Stdlib verifier and re-analysis for T-1970 end-game w-exponent data.

Checks the ten 40-bit j=0 curve certificates, reconstructs every planted target
from the engine seed, verifies every recovered scalar by [k]P = Q, decodes the
shipped 4800 rows, refits the per-w table and cluster-bootstrap intervals, and
prints the compact expected-result JSON on the last stdout line.
"""
import base64
import gzip
import json
import math
import pathlib
import random
import statistics
import struct
import sys

HERE = pathlib.Path(__file__).resolve().parent
WS = [2, 4, 8, 16, 32, 64, 128, 256]
SEED = 19702026
MASK64 = (1 << 64) - 1
BOOT_B = 5000
BOOT_SEED = 20261219


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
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
        lam = (3 * x1 * x1) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    if k == 0 or P is None:
        return None
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p)
        B = ec_add(B, B, p)
        k >>= 1
    return R


def mix64(z):
    z = (z + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


class Rng:
    def __init__(self, seed):
        self.s = 0x123456789ABCDEF0 if seed == 0 else (seed & MASK64)

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def below(self, n):
        return (self.next() * n) >> 64

    def nonzero(self, n):
        v = self.below(n)
        return 1 if v == 0 else v


def target_seed(trial):
    return mix64((SEED ^ (((trial + 1) * 0x9DDFEA08EB382D69) & MASK64) ^ 0x544152474554) & MASK64)


def certify_curves(curves):
    for c in curves:
        p = c["p"]
        b = c["b"]
        r = c["r"]
        beta = c["beta"]
        lam = c["lambda"]
        px, py = c["P"]
        assert is_prime(p) and is_prime(r), ("primality", p, r)
        assert p.bit_length() == 40 and r.bit_length() == 40
        assert p % 3 == 1 and beta != 1 and lam != 1
        assert (beta * beta + beta + 1) % p == 0
        assert (lam * lam + lam + 1) % r == 0
        assert (py * py - (px * px * px + b)) % p == 0
        P = (px, py)
        assert ec_mul(r, P, p) is None, ("order", p)
        phiP = (beta * px % p, py)
        assert ec_mul(lam, P, p) == phiP, ("lambda", p)
        phi2P = (beta * beta % p * px % p, py)
        assert ec_mul(lam * lam % r, P, p) == phi2P, ("lambda2", p)


def unpack_rows(path):
    blob = base64.b64decode(path.read_bytes())
    raw = gzip.decompress(blob)
    rec_size = 41
    assert len(raw) == 4800 * rec_size, (len(raw), 4800 * rec_size)
    rows = []
    seen = set()
    off = 0
    for _ in range(4800):
        wc, cu, trial, a10, a14 = struct.unpack_from("<BBHII", raw, off)
        off += 12
        k10 = int.from_bytes(raw[off:off + 5], "little")
        k14 = int.from_bytes(raw[off + 5:off + 10], "little")
        off += 10
        dpv10, dpv14, coll10, coll14 = struct.unpack_from("<HHHH", raw, off)
        off += 8
        flags, u14, u10, z14, d14h, d14f = struct.unpack_from("<BHHHHH", raw, off)
        off += 11
        assert wc < 8 and cu < 10 and trial < 600
        assert (wc, cu, trial) not in seen
        seen.add((wc, cu, trial))
        rows.append({
            "w": WS[wc], "curve": cu, "trial": trial,
            "adds10": a10, "adds14": a14,
            "k10": k10, "k14": k14,
            "ok10": flags & 1, "ok14": (flags >> 1) & 1, "cap_hit": (flags >> 2) & 1,
            "dpv10": dpv10, "dpv14": dpv14, "coll10": coll10, "coll14": coll14,
            "unpaid14": u14, "unpaid10": u10, "zero14_before": z14,
            "dp14_hits": d14h, "dp14_first_hits": d14f,
        })
    assert len(seen) == 4800 and off == len(raw)
    return rows


def ols_slope(wlist, ylist):
    xs = [math.log(w) for w in wlist]
    ys = [math.log(y) for y in ylist]
    xm = sum(xs) / len(xs)
    ym = sum(ys) / len(ys)
    return sum((x - xm) * (y - ym) for x, y in zip(xs, ys)) / sum((x - xm) ** 2 for x in xs)


def quad_fit(wlist, ylist):
    xs = [math.log(w) for w in wlist]
    ys = [math.log(y) for y in ylist]
    S = [[0.0] * 3 for _ in range(3)]
    T = [0.0] * 3
    for x, y in zip(xs, ys):
        v = [1.0, x, x * x]
        for i in range(3):
            T[i] += v[i] * y
            for j in range(3):
                S[i][j] += v[i] * v[j]
    for i in range(3):
        piv = S[i][i]
        for j in range(i, 3):
            S[i][j] /= piv
        T[i] /= piv
        for k in range(3):
            if k != i:
                f = S[k][i]
                for j in range(i, 3):
                    S[k][j] -= f * S[i][j]
                T[k] -= f * T[i]
    return T


def hinge_fit(wlist, ylist, w0):
    xs = [math.log(w) for w in wlist]
    ys = [math.log(y) for y in ylist]
    x0 = math.log(w0)
    S = [[0.0] * 3 for _ in range(3)]
    T = [0.0] * 3
    for x, y in zip(xs, ys):
        v = [1.0, x, max(0.0, x - x0)]
        for i in range(3):
            T[i] += v[i] * y
            for j in range(3):
                S[i][j] += v[i] * v[j]
    for i in range(3):
        piv = S[i][i]
        for j in range(i, 3):
            S[i][j] /= piv
        T[i] /= piv
        for k in range(3):
            if k != i:
                f = S[k][i]
                for j in range(i, 3):
                    S[k][j] -= f * S[i][j]
                T[k] -= f * T[i]
    a, b, c = T
    return b, b + c, c, a


def ci95(vals):
    s = sorted(vals)
    n = len(s)
    return [s[int(0.025 * n)], s[int(0.975 * n)]]


def main():
    curves = json.loads((HERE / "curves40.json").read_text(encoding="utf-8"))["curves"]
    assert len(curves) == 10
    certify_curves(curves)
    rows = unpack_rows(HERE / "rows_pack.bin.gz.b64")

    # Reconstruct each planted target and verify every recovered scalar by [k]P = Q.
    n_of_trial = {}
    Q_of_trial = {}
    for trial in range(600):
        cu = trial % 10
        c = curves[cu]
        rng = Rng(target_seed(trial))
        n = rng.nonzero(c["r"])
        P = (c["P"][0], c["P"][1])
        Q = ec_mul(n, P, c["p"])
        assert Q is not None
        n_of_trial[trial] = n
        Q_of_trial[trial] = Q
    scalar_cache = {}
    scalar_entries_verified = 0
    for row in rows:
        cu = row["curve"]
        c = curves[cu]
        r = c["r"]
        w = row["w"]
        P = (c["P"][0], c["P"][1])
        assert row["ok10"] == 1 and row["ok14"] == 1 and row["cap_hit"] == 0
        assert row["k10"] == row["k14"]
        assert row["k10"] < r and row["k14"] < r
        assert row["adds10"] % w == 0 and row["adds14"] % w == 0
        assert row["adds14"] >= row["adds10"]
        k = row["k10"]
        key = (cu, k)
        if key not in scalar_cache:
            ok = ec_mul(k, P, c["p"]) == Q_of_trial[row["trial"]]
            assert ok, ("scalar_check", cu, k)
            scalar_cache[key] = ok
        assert k == n_of_trial[row["trial"]]
        assert scalar_cache[key]
        # Both shipped scalar columns (k10 and k14) are equal and verified by this certificate.
        scalar_entries_verified += 2
    assert len(scalar_cache) == 600

    # Per-w table and per-curve means for cluster bootstrap.
    by = {(w, cu): [] for w in WS for cu in range(10)}
    for row in rows:
        w = row["w"]
        cu = row["curve"]
        c = curves[cu]
        ideal = math.sqrt(math.pi * c["r"] / 12.0)
        a10 = row["adds10"]
        a14 = row["adds14"]
        inc = a14 - a10
        delay = (a14 // w) - (a10 // w)
        rec = {
            "inc": inc,
            "incn": inc / ideal,
            "delay": delay,
            "delay14": delay / 16384.0,
            "delay10": delay / 1024.0,
            "unpaid14": row["unpaid14"],
            "unpaid10": row["unpaid10"],
            "zero14": row["zero14_before"],
            "dpv10": row["dpv10"], "dpv14": row["dpv14"],
            "coll10": row["coll10"], "coll14": row["coll14"],
            "adds10": a10, "adds14": a14,
            "rounds10": a10 // w, "rounds14": a14 // w,
        }
        by[(w, cu)].append(rec)

    fields = ["inc", "incn", "delay", "delay14", "delay10", "unpaid14", "unpaid10",
              "zero14", "dpv10", "dpv14", "coll10", "coll14", "adds10", "adds14",
              "rounds10", "rounds14"]
    cm = {f: {w: [statistics.mean(x[f] for x in by[(w, cu)]) for cu in range(10)] for w in WS}
          for f in fields}
    means = {f: {w: statistics.mean(cm[f][w]) for w in WS} for f in fields}

    per_w = []
    max_cap_fraction = 0.0
    cap_events = 0
    for w in WS:
        vals = [x for cu in range(10) for x in by[(w, cu)]]
        assert len(vals) == 600
        incn_vals = [x["incn"] for x in vals]
        sd = statistics.stdev(incn_vals)
        m = statistics.mean(incn_vals)
        sv = sorted(incn_vals)
        cap_fraction = 0.0
        for row in rows:
            if row["w"] != w:
                continue
            c = curves[row["curve"]]
            cap_rounds = 256 * math.ceil(math.sqrt(c["r"]))
            cap_fraction = max(cap_fraction, (row["adds14"] // w) / cap_rounds)
            cap_events += row["cap_hit"]
        max_cap_fraction = max(max_cap_fraction, cap_fraction)
        per_w.append({
            "w": w, "N": 600,
            "mean_inc_raw": means["inc"][w],
            "mean_inc_ideal": m,
            "sd_inc_ideal": sd,
            "cv_inc_ideal": sd / m,
            "p5_inc_ideal": sv[int(0.05 * len(sv))],
            "zero_share": sum(1 for v in incn_vals if v == 0.0) / 600.0,
            "mean_adds10": means["adds10"][w],
            "mean_adds14": means["adds14"][w],
            "mean_delay_additions": means["delay"][w],
            "delay_in_2pow14": means["delay14"][w],
            "delay_in_2pow10": means["delay10"][w],
            "mean_unpaid14": means["unpaid14"][w],
            "mean_unpaid10": means["unpaid10"][w],
            "mean_zero14_before": means["zero14"][w],
            "share_unpaid14": means["unpaid14"][w] / w,
            "share_zero14_before": means["zero14"][w] / w,
            "mean_dpv10": means["dpv10"][w],
            "mean_dpv14": means["dpv14"][w],
            "mean_coll10": means["coll10"][w],
            "mean_coll14": means["coll14"][w],
            "max_rounds14_over_cap": cap_fraction,
        })
    assert cap_events == 0

    inc_means = [means["incn"][w] for w in WS]
    raw_means = [means["inc"][w] for w in WS]
    delay14_means = [means["delay14"][w] for w in WS]
    zero14_means = [means["zero14"][w] for w in WS]

    # Trial-level arrays for the paired-instance bootstrap: the same 600 trial
    # seeds are paired across all eight w cells.
    trial_incn = {w: [0.0] * 600 for w in WS}
    trial_delay = {w: [0.0] * 600 for w in WS}
    for row in rows:
        w = row["w"]
        t = row["trial"]
        ideal = math.sqrt(math.pi * curves[row["curve"]]["r"] / 12.0)
        trial_incn[w][t] = (row["adds14"] - row["adds10"]) / ideal
        trial_delay[w][t] = ((row["adds14"] // w) - (row["adds10"] // w)) / 16384.0

    boot = {k: [] for k in ["slope_all", "slope_ge4", "slope_le16", "slope_ge32",
                             "slope_4_64", "quad_c", "hinge16_c", "hinge32_c",
                             "hinge64_c", "slope_delay_all", "slope_delay_ge4",
                             "slope_zero14_ge32"]}
    rng = random.Random(BOOT_SEED)
    for _ in range(BOOT_B):
        draw = [rng.randrange(10) for _ in range(10)]

        def bm(field, w):
            arr = cm[field][w]
            return sum(arr[i] for i in draw) / 10.0

        inc_all = [bm("incn", w) for w in WS]
        boot["slope_all"].append(ols_slope(WS, inc_all))
        boot["slope_ge4"].append(ols_slope(WS[1:], inc_all[1:]))
        boot["slope_le16"].append(ols_slope(WS[:4], inc_all[:4]))
        boot["slope_ge32"].append(ols_slope(WS[4:], inc_all[4:]))
        boot["slope_4_64"].append(ols_slope([4, 8, 16, 32, 64], inc_all[1:6]))
        boot["quad_c"].append(quad_fit(WS, inc_all)[2])
        boot["hinge16_c"].append(hinge_fit(WS, inc_all, 16)[2])
        boot["hinge32_c"].append(hinge_fit(WS, inc_all, 32)[2])
        boot["hinge64_c"].append(hinge_fit(WS, inc_all, 64)[2])
        delay = [bm("delay14", w) for w in WS]
        boot["slope_delay_all"].append(ols_slope(WS, delay))
        boot["slope_delay_ge4"].append(ols_slope(WS[1:], delay[1:]))
        z = [bm("zero14", w) for w in WS[4:]]
        boot["slope_zero14_ge32"].append(ols_slope(WS[4:], z))

    paired = {k: [] for k in ["slope_all", "slope_ge4", "slope_le16", "slope_ge32",
                               "slope_4_64", "quad_c", "quad_ge4_c", "hinge16_c",
                               "hinge32_c", "hinge64_c", "slope_delay_all"]}
    rng2 = random.Random(BOOT_SEED + 1)
    for _ in range(BOOT_B):
        idx = [rng2.randrange(600) for _ in range(600)]
        inc_all = [sum(trial_incn[w][t] for t in idx) / 600.0 for w in WS]
        paired["slope_all"].append(ols_slope(WS, inc_all))
        paired["slope_ge4"].append(ols_slope(WS[1:], inc_all[1:]))
        paired["slope_le16"].append(ols_slope(WS[:4], inc_all[:4]))
        paired["slope_ge32"].append(ols_slope(WS[4:], inc_all[4:]))
        paired["slope_4_64"].append(ols_slope([4, 8, 16, 32, 64], inc_all[1:6]))
        paired["quad_c"].append(quad_fit(WS, inc_all)[2])
        paired["quad_ge4_c"].append(quad_fit(WS[1:], inc_all[1:])[2])
        paired["hinge16_c"].append(hinge_fit(WS, inc_all, 16)[2])
        paired["hinge32_c"].append(hinge_fit(WS, inc_all, 32)[2])
        paired["hinge64_c"].append(hinge_fit(WS, inc_all, 64)[2])
        delay = [sum(trial_delay[w][t] for t in idx) / 600.0 for w in WS]
        paired["slope_delay_all"].append(ols_slope(WS, delay))

    slope_all = ols_slope(WS, inc_means)
    slope_raw_all = ols_slope(WS, raw_means)
    slope_ge4 = ols_slope(WS[1:], inc_means[1:])
    slope_le16 = ols_slope(WS[:4], inc_means[:4])
    slope_ge32 = ols_slope(WS[4:], inc_means[4:])
    slope_4_64 = ols_slope([4, 8, 16, 32, 64], inc_means[1:6])
    quad_a, quad_b, quad_c = quad_fit(WS, inc_means)
    quad_ge4_c = quad_fit(WS[1:], inc_means[1:])[2]
    hinges = {}
    for w0 in (16, 32, 64):
        lo, hi, bend, icpt = hinge_fit(WS, inc_means, w0)
        hinges[str(w0)] = {"low_slope": lo, "high_slope": hi, "bend": bend,
                           "bend_ci95_curve_cluster": ci95(boot["hinge%d_c" % w0]),
                           "bend_ci95_paired": ci95(paired["hinge%d_c" % w0])}
    local_slopes = []
    for i in range(len(WS) - 1):
        local_slopes.append({
            "from": WS[i], "to": WS[i + 1],
            "slope": math.log(inc_means[i + 1] / inc_means[i]) / math.log(WS[i + 1] / WS[i]),
        })
    status = {
        "slope_all": slope_all,
        "slope_all_ci95": ci95(boot["slope_all"]),
        "slope_all_ci95_paired": ci95(paired["slope_all"]),
        "slope_raw_all": slope_raw_all,
        "slope_all_ge4": slope_ge4,
        "slope_all_ge4_ci95": ci95(boot["slope_ge4"]),
        "slope_all_ge4_ci95_paired": ci95(paired["slope_ge4"]),
        "slope_le16": slope_le16,
        "slope_le16_ci95": ci95(boot["slope_le16"]),
        "slope_le16_ci95_paired": ci95(paired["slope_le16"]),
        "slope_ge32": slope_ge32,
        "slope_ge32_ci95": ci95(boot["slope_ge32"]),
        "slope_ge32_ci95_paired": ci95(paired["slope_ge32"]),
        "slope_4_to_64": slope_4_64,
        "slope_4_to_64_ci95": ci95(boot["slope_4_64"]),
        "slope_4_to_64_ci95_paired": ci95(paired["slope_4_64"]),
        "quadratic_log_curvature": quad_c,
        "quadratic_log_curvature_ci95": ci95(boot["quad_c"]),
        "quadratic_log_curvature_ci95_paired": ci95(paired["quad_c"]),
        "quadratic_log_curvature_ge4": quad_ge4_c,
        "quadratic_log_curvature_ge4_ci95_paired": ci95(paired["quad_ge4_c"]),
        "hinges": hinges,
        "local_slopes": local_slopes,
        "delay14_slope_all": ols_slope(WS, delay14_means),
        "delay14_slope_all_ci95": ci95(boot["slope_delay_all"]),
        "delay14_slope_all_ci95_paired": ci95(paired["slope_delay_all"]),
        "delay14_slope_ge4": ols_slope(WS[1:], delay14_means[1:]),
        "delay14_slope_ge4_ci95": ci95(boot["slope_delay_ge4"]),
        "bootstrap_resamples": BOOT_B,
        "bootstrap_seed": BOOT_SEED,
        "prob_boot_slope_ge_1": sum(1 for x in boot["slope_all"] if x >= 1.0) / BOOT_B,
        "prob_boot_slope_le_0_5": sum(1 for x in boot["slope_all"] if x <= 0.5) / BOOT_B,
        "zero14_before_slope_ge32": ols_slope(WS[4:], zero14_means[4:]),
        "zero14_before_slope_ge32_ci95": ci95(boot["slope_zero14_ge32"]),
        "unpaid14_slope_ge32": ols_slope(WS[4:], [means["unpaid14"][w] for w in WS[4:]]),
    }

    expected = {
        "ok": True,
        "task": "T-1970",
        "curves_certified": 10,
        "rows": 4800,
        "rows_per_w": 600,
        "scalar_entries_verified": scalar_entries_verified,
        "unique_scalar_certificates": len(scalar_cache),
        "all_ok": True,
        "cap_events": cap_events,
        "max_cap_fraction": round(max_cap_fraction, 6),
        "slope_all": round(slope_all, 5),
        "slope_all_ci95_curve_cluster": [round(x, 5) for x in status["slope_all_ci95"]],
        "slope_all_ci95_paired": [round(x, 5) for x in status["slope_all_ci95_paired"]],
        "slope_ge4": round(slope_ge4, 5),
        "slope_ge4_ci95_paired": [round(x, 5) for x in status["slope_all_ge4_ci95_paired"]],
        "slope_ge32": round(slope_ge32, 5),
        "slope_ge32_ci95": [round(x, 5) for x in status["slope_ge32_ci95"]],
        "slope_ge32_ci95_paired": [round(x, 5) for x in status["slope_ge32_ci95_paired"]],
        "quad_curvature_ge4": round(status["quadratic_log_curvature_ge4"], 5),
        "quad_curvature_ge4_ci95_paired": [round(x, 5) for x in status["quadratic_log_curvature_ge4_ci95_paired"]],
        "delay14_slope_all": round(status["delay14_slope_all"], 5),
        "delay14_slope_all_ci95_paired": [round(x, 5) for x in status["delay14_slope_all_ci95_paired"]],
        "zero14_before_slope_ge32": round(status["zero14_before_slope_ge32"], 5),
        "unpaid14_w256": round(means["unpaid14"][256], 5),
        "share_zero14_before_w256": round(means["zero14"][256] / 256.0, 5),
    }

    # Full analysis JSON is also written next to the verifier for convenience.
    full = {
        "integrity": {
            "curves_certified": 10,
            "rows": 4800,
            "rows_per_w": 600,
            "scalar_entries_verified": scalar_entries_verified,
            "unique_scalar_certificates": len(scalar_cache),
            "cap_events": cap_events,
            "restarts": 0,
            "max_rounds14_over_cap": max_cap_fraction,
            "seed": SEED,
        },
        "per_w": per_w,
        "slopes_and_bends": status,
    }
    # limit accidental giant output; this file is small
    (HERE / "analysis_results.json").write_text(json.dumps(full, indent=2), encoding="utf-8")

    print("T-1970 verifier: 10 curves certified, 4800 rows, 9600 scalar entries checked, 600 unique [k]P=Q certificates")
    print("w  mean_inc_ideal  per_walker_delay   delay/2^14  unpaid14  zero14_before")
    for row in per_w:
        print("%3d %14.5f %17.1f %11.4f %9.3f %14.3f" % (
            row["w"], row["mean_inc_ideal"], row["mean_delay_additions"],
            row["delay_in_2pow14"], row["mean_unpaid14"], row["mean_zero14_before"]))
    print("log-log slope all = %.5f CI [%.5f, %.5f]; w>=32 slope = %.5f CI [%.5f, %.5f]" % (
        slope_all, status["slope_all_ci95"][0], status["slope_all_ci95"][1],
        slope_ge32, status["slope_ge32_ci95"][0], status["slope_ge32_ci95"][1]))
    print("ECDLP_RESULT_JSON: " + json.dumps(expected, separators=(",", ":"), sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
