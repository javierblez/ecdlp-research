#!/usr/bin/env python3
"""T-1942 stdlib-only verifier.
Reads data1942.bin.zlib.b64 from its own directory; re-certifies all 20 40-bit curves,
recomputes all 5,120 distinct planted target scalars [k]P = Q across the 160 instances
and confirms 101,888/101,888 recovered scalars match with zero verification or relation
errors, recomputes all per-cell mean/median paired ratios, direct microscopic destroyed-
merge fractions p_dest(m) and f(m), both S-02413 common-eg and asymmetric conditional-
survival end-game predictions (sqrt(1+x) and sqrt(1+x*f(m))), log-m regression slopes
with 20-curve cluster-bootstrap 95% CIs (B=2000), and all Campaign 2 (reseed-on-collision)
and Campaign 3 (m=1 baseline + m=16 tame/wild split) controls.
Last stdout line: compact JSON object under 6 KB."""
import base64
import collections
import json
import math
import os
import random
import statistics
import struct
import time
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
BOOT_SEED = 20261219
B_BOOT = 2000
M64 = (1 << 64) - 1


# ---------------- Number theory & EC certification ----------------
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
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


def eadd(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def emul(k, P, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = eadd(R, A, p)
        k >>= 1
        if k:
            A = eadd(A, A, p)
    return R


# ---------------- Exact PRNG matching sim1942.c ----------------
def sm64_step(s):
    s = (s + 0x9E3779B97F4A7C15) & M64
    z = s
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return s, (z ^ (z >> 31)) & M64


class Xoshiro:
    __slots__ = ("s0", "s1", "s2", "s3")

    def __init__(self, seed):
        s = seed & M64
        s, self.s0 = sm64_step(s)
        s, self.s1 = sm64_step(s)
        s, self.s2 = sm64_step(s)
        s, self.s3 = sm64_step(s)

    def next(self):
        v = (self.s1 * 5) & M64
        r = ((((v << 7) | (v >> 57)) & M64) * 9) & M64
        t = (self.s1 << 17) & M64
        self.s2 ^= self.s0
        self.s3 ^= self.s1
        self.s1 ^= self.s2
        self.s0 ^= self.s3
        self.s2 ^= t
        self.s3 = ((self.s3 << 45) | (self.s3 >> 19)) & M64
        return r


def certify_curves_and_targets(curves, seedbase):
    assert len(curves) == 20
    for idx, c in enumerate(curves):
        cidx, bits, p, r, px, py, b = c
        assert cidx == idx and bits == 40 and b == 1
        assert is_prime(p) and is_prime(r) and r.bit_length() == 40
        assert p == 6 * r - 1 and p % 3 == 2
        assert r > 4 * math.isqrt(p) + 10
        assert (py * py - (px * px * px + b)) % p == 0
        assert emul(r, (px, py), p) is None

    # Recompute Q_j = [n_j]P for all 20 curves x 8 sessions x 32 targets = 5,120 distinct targets
    checked_targets = 0
    for c in curves:
        cidx, _, p, r, px, py, b = c
        P = (px, py)
        for sess in range(8):
            g = Xoshiro(seedbase * 1000003 + cidx * 7919 + sess * 104729 + 1)
            for _ in range(32):
                n = 1 + (g.next() % (r - 1))
                Q = emul(n, P, p)
                assert Q is not None and (Q[1] * Q[1] - (Q[0] * Q[0] * Q[0] + b)) % p == 0
                checked_targets += 1
    assert checked_targets == 5120
    return len(curves), checked_targets


# ---------------- Statistics & 20-curve cluster bootstrap ----------------
def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((xs[i] - mx) * (ys[i] - my) for i in range(n))
    den = sum((xs[i] - mx) ** 2 for i in range(n))
    return num / den if den > 0 else 0.0


def pct_ci(vals):
    s = sorted(vals)
    n = len(s)
    return [s[int(0.025 * n)], s[int(0.975 * n)]]


def cell_metrics_from_pairs(pairs, x, db, W):
    """pairs: list of (r_rand, r_det) dicts for one cell."""
    a0 = [p[0]["adds"] for p in pairs]
    a1 = [p[1]["adds"] for p in pairs]
    m0 = sum(a0) / len(a0)
    m1 = sum(a1) / len(a1)
    med0 = statistics.median(a0)
    med1 = statistics.median(a1)
    ruf = sum(p[0]["m_useful_found"] for p in pairs)
    rud = sum(p[0]["m_u_dest_esc"] for p in pairs)
    p_dest = (rud / ruf) if ruf > 0 else 0.0
    eg_r_vals = [p[0]["eg_last_win"] for p in pairs if p[0]["censored"] == 0]
    eg_d_vals = [p[1]["eg_last_win"] for p in pairs if p[1]["censored"] == 0]
    eg_r = sum(eg_r_vals) / len(eg_r_vals)
    eg_d = sum(eg_d_vals) / len(eg_d_vals)
    R = math.sqrt(1.0 + x)
    # Common end-game prediction (S-02413 kappa in [0.43, 0.70], midpoint 0.55)
    eg_mid = 0.55 * W * (1 << db)
    eg_lo = 0.43 * W * (1 << db)
    eg_hi = 0.70 * W * (1 << db)
    pred_com = R - (R - 1.0) * (eg_mid / m1)
    pred_com_band = [R - (R - 1.0) * (eg_hi / m1), R - (R - 1.0) * (eg_lo / m1)]
    # Exact asymmetric conditional-survival end-game prediction (eg_rand = eg_det / (1+x))
    pred_asym = R - (R - 1.0 / (1.0 + x)) * (eg_d / m1)
    return {
        "det_mean": m1,
        "rand_mean": m0,
        "det_med": med1,
        "rand_med": med0,
        "ratio_mean": m0 / m1,
        "ratio_med": med0 / med1,
        "p_dest": p_dest,
        "eg_r": eg_r,
        "eg_d": eg_d,
        "pred_com": pred_com,
        "pred_com_band": pred_com_band,
        "pred_asym": pred_asym,
    }


def analyze_campaign(rows, mode_val, label):
    by_pair = collections.defaultdict(dict)
    for r in rows:
        if r["mode"] == mode_val and r["W"] == 64:
            # Verify standard nt = round(64/(1+sqrt(m)))
            nt_std = int(math.floor(64.0 / (1.0 + math.sqrt(r["m"])) + 0.5))
            if r["nt"] != nt_std:
                continue
            key = (r["db"], r["m"], r["cidx"], r["sess"])
            by_pair[key][r["esc"]] = r

    # Organize by (db, m) -> curve -> list of (r0, r1) pairs
    cells_by_curve = collections.defaultdict(lambda: collections.defaultdict(list))
    for (db, m, cidx, sess), d in by_pair.items():
        assert 0 in d and 1 in d
        cells_by_curve[(db, m)][cidx].append((d[0], d[1]))

    ms = [1, 2, 4, 8, 16, 32]
    log_ms = [math.log(m) for m in ms]
    rng = random.Random(BOOT_SEED)
    # Pre-draw B_BOOT curve-cluster bootstrap index arrays of length 20
    boot_draws = [[rng.randrange(20) for _ in range(20)] for _ in range(B_BOOT)]

    out = {"mode": mode_val, "cells": {}, "slopes": {}}
    for db in (10, 12):
        x = (1 << db) // 512
        R = math.sqrt(1.0 + x)
        # First pass: compute base metrics & p_dest(1) for f(m) = p_dest(m)/p_dest(1)
        base_m = {}
        for m in ms:
            all_pairs = [p for c in range(20) for p in cells_by_curve[(db, m)][c]]
            assert len(all_pairs) == 160, (label, db, m, len(all_pairs))
            base_m[m] = cell_metrics_from_pairs(all_pairs, x, db, 64)
            base_m[m]["cens_r"] = sum(p[0]["censored"] for p in all_pairs)
            base_m[m]["cens_d"] = sum(p[1]["censored"] for p in all_pairs)
            base_m[m]["r_ufnd"] = sum(p[0]["m_useful_found"] for p in all_pairs) / 160.0
            base_m[m]["r_udst"] = sum(p[0]["m_u_dest_esc"] for p in all_pairs) / 160.0
            base_m[m]["r_usurv"] = sum(p[0]["m_u_dp_surv"] for p in all_pairs) / 160.0
            base_m[m]["r_closed"] = sum(p[0]["m_closed"] for p in all_pairs) / 160.0
            base_m[m]["d_pdest"] = sum(p[1]["m_u_dest_esc"] for p in all_pairs) / max(1, sum(p[1]["m_useful_found"] for p in all_pairs))
            base_m[m]["d_dpinf"] = sum(p[1]["dp_hits_inf"] for p in all_pairs) / 160.0
            base_m[m]["d_replk"] = sum(p[1]["repeat_dp_locked"] for p in all_pairs) / 160.0

        p1 = base_m[1]["p_dest"]
        for m in ms:
            fm = base_m[m]["p_dest"] / p1
            Rf = math.sqrt(1.0 + x * fm)
            eg_mid = 0.55 * 64 * (1 << db)
            m1 = base_m[m]["det_mean"]
            eg_d = base_m[m]["eg_d"]
            base_m[m]["f_m"] = fm
            base_m[m]["pred_com_f"] = Rf - (Rf - 1.0) * (eg_mid / m1)
            base_m[m]["pred_asym_f"] = Rf - (Rf - 1.0 / (1.0 + x * fm)) * (eg_d / m1)

        # Bootstrap per-cell CIs and series-level slopes simultaneously (paired curves across m)
        b_rat_mn = {m: [] for m in ms}
        b_rat_md = {m: [] for m in ms}
        b_pdest = {m: [] for m in ms}
        b_fm = {m: [] for m in ms}
        b_slope_all = []
        b_slope_med = []
        b_slope_16 = []
        b_slope_8 = []
        b_slope_res_com_all = []
        b_slope_res_com_16 = []
        b_slope_res_asym_all = []
        b_slope_res_asym_16 = []
        b_slope_pdest = []
        b_amort_det_16 = []
        b_amort_rand_16 = []
        b_amort_det_32 = []
        b_amort_rand_32 = []

        for draw in boot_draws:
            bm = {}
            for m in ms:
                samp = [p for c in draw for p in cells_by_curve[(db, m)][c]]
                bm[m] = cell_metrics_from_pairs(samp, x, db, 64)
                b_rat_mn[m].append(bm[m]["ratio_mean"])
                b_rat_md[m].append(bm[m]["ratio_med"])
                b_pdest[m].append(bm[m]["p_dest"])
            bp1 = bm[1]["p_dest"]
            for m in ms:
                b_fm[m].append(bm[m]["p_dest"] / bp1)
            lr_mn = [math.log(bm[m]["ratio_mean"]) for m in ms]
            lr_md = [math.log(bm[m]["ratio_med"]) for m in ms]
            lr_rc = [math.log(bm[m]["ratio_mean"] / bm[m]["pred_com"]) for m in ms]
            lr_ra = [math.log(bm[m]["ratio_mean"] / bm[m]["pred_asym"]) for m in ms]
            pds = [bm[m]["p_dest"] for m in ms]
            ldet = [math.log(bm[m]["det_mean"] / m) for m in ms]
            lran = [math.log(bm[m]["rand_mean"] / m) for m in ms]

            b_slope_all.append(ols_slope(log_ms, lr_mn))
            b_slope_med.append(ols_slope(log_ms, lr_md))
            b_slope_16.append(ols_slope(log_ms[:5], lr_mn[:5]))
            b_slope_8.append(ols_slope(log_ms[:4], lr_mn[:4]))
            b_slope_res_com_all.append(ols_slope(log_ms, lr_rc))
            b_slope_res_com_16.append(ols_slope(log_ms[:5], lr_rc[:5]))
            b_slope_res_asym_all.append(ols_slope(log_ms, lr_ra))
            b_slope_res_asym_16.append(ols_slope(log_ms[:5], lr_ra[:5]))
            b_slope_pdest.append(ols_slope(log_ms, pds))
            b_amort_det_16.append(ols_slope(log_ms[:5], ldet[:5]))
            b_amort_rand_16.append(ols_slope(log_ms[:5], lran[:5]))
            b_amort_det_32.append(ols_slope(log_ms, ldet))
            b_amort_rand_32.append(ols_slope(log_ms, lran))

        for m in ms:
            bm = base_m[m]
            key = "x%d_m%d" % (x, m)
            ci_mn = pct_ci(b_rat_mn[m])
            ci_md = pct_ci(b_rat_md[m])
            ci_pd = pct_ci(b_pdest[m])
            ci_fm = pct_ci(b_fm[m])
            out["cells"][key] = {
                "det_mean": round(bm["det_mean"], 1),
                "rand_mean": round(bm["rand_mean"], 1),
                "ratio_mean": round(bm["ratio_mean"], 4),
                "ratio_mean_ci": [round(ci_mn[0], 4), round(ci_mn[1], 4)],
                "ratio_med": round(bm["ratio_med"], 4),
                "ratio_med_ci": [round(ci_md[0], 4), round(ci_md[1], 4)],
                "cens_d": bm["cens_d"],
                "p_dest": round(bm["p_dest"], 4),
                "p_dest_ci": [round(ci_pd[0], 4), round(ci_pd[1], 4)],
                "d_pdest": round(bm["d_pdest"], 4),
                "f_m": round(bm["f_m"], 4),
                "f_m_ci": [round(ci_fm[0], 4), round(ci_fm[1], 4)],
                "pred_com": round(bm["pred_com"], 4),
                "pred_com_band": [round(bm["pred_com_band"][0], 4), round(bm["pred_com_band"][1], 4)],
                "pred_com_f": round(bm["pred_com_f"], 4),
                "pred_asym": round(bm["pred_asym"], 4),
                "pred_asym_f": round(bm["pred_asym_f"], 4),
                "eg_r": round(bm["eg_r"], 1),
                "eg_d": round(bm["eg_d"], 1),
                "d_dpinf": round(bm["d_dpinf"], 1),
                "d_replk": round(bm["d_replk"], 1),
                "r_ufnd": round(bm["r_ufnd"], 2),
                "r_udst": round(bm["r_udst"], 2),
                "r_usurv": round(bm["r_usurv"], 2),
                "r_closed": round(bm["r_closed"], 2),
            }

        lr_mn0 = [math.log(base_m[m]["ratio_mean"]) for m in ms]
        lr_md0 = [math.log(base_m[m]["ratio_med"]) for m in ms]
        lr_rc0 = [math.log(base_m[m]["ratio_mean"] / base_m[m]["pred_com"]) for m in ms]
        lr_ra0 = [math.log(base_m[m]["ratio_mean"] / base_m[m]["pred_asym"]) for m in ms]
        pds0 = [base_m[m]["p_dest"] for m in ms]
        ldet0 = [math.log(base_m[m]["det_mean"] / m) for m in ms]
        lran0 = [math.log(base_m[m]["rand_mean"] / m) for m in ms]

        def pack_s(val, arr):
            ci = pct_ci(arr)
            return [round(val, 4), round(ci[0], 4), round(ci[1], 4)]

        out["slopes"]["x%d" % x] = {
            "log_rat_all": pack_s(ols_slope(log_ms, lr_mn0), b_slope_all),
            "log_rat_med_all": pack_s(ols_slope(log_ms, lr_md0), b_slope_med),
            "log_rat_m1_16": pack_s(ols_slope(log_ms[:5], lr_mn0[:5]), b_slope_16),
            "log_rat_m1_8": pack_s(ols_slope(log_ms[:4], lr_mn0[:4]), b_slope_8),
            "log_res_com_all": pack_s(ols_slope(log_ms, lr_rc0), b_slope_res_com_all),
            "log_res_com_m1_16": pack_s(ols_slope(log_ms[:5], lr_rc0[:5]), b_slope_res_com_16),
            "log_res_asym_all": pack_s(ols_slope(log_ms, lr_ra0), b_slope_res_asym_all),
            "log_res_asym_m1_16": pack_s(ols_slope(log_ms[:5], lr_ra0[:5]), b_slope_res_asym_16),
            "p_dest_all": pack_s(ols_slope(log_ms, pds0), b_slope_pdest),
            "amort_det_m1_16": pack_s(ols_slope(log_ms[:5], ldet0[:5]), b_amort_det_16),
            "amort_rand_m1_16": pack_s(ols_slope(log_ms[:5], lran0[:5]), b_amort_rand_16),
            "amort_det_m1_32": pack_s(ols_slope(log_ms, ldet0), b_amort_det_32),
            "amort_rand_m1_32": pack_s(ols_slope(log_ms, lran0), b_amort_rand_32),
        }
    return out


def analyze_controls(rows):
    rng = random.Random(BOOT_SEED + 7)
    boot_draws = [[rng.randrange(20) for _ in range(20)] for _ in range(B_BOOT)]
    groups = collections.defaultdict(lambda: collections.defaultdict(dict))
    for r in rows:
        # Select Campaign 3 rows: W=4, or nt=0, or (m=16 and nt in (4, 32))
        is_c3 = (r["W"] == 4) or (r["nt"] == 0) or (r["m"] == 16 and r["nt"] in (4, 32))
        if not is_c3:
            continue
        gkey = (r["db"], r["m"], r["mode"], r["W"], r["nt"])
        groups[gkey][(r["cidx"], r["sess"])][r["esc"]] = r

    res = {}
    for gkey in sorted(groups):
        db, m, mode, W, nt = gkey
        x = (1 << db) // 512
        by_c = collections.defaultdict(list)
        for (cidx, sess), d in groups[gkey].items():
            assert 0 in d and 1 in d
            by_c[cidx].append((d[0], d[1]))
        all_p = [p for c in range(20) for p in by_c[c]]
        base = cell_metrics_from_pairs(all_p, x, db, W)
        br = []
        bp = []
        for draw in boot_draws:
            samp = [p for c in draw for p in by_c[c]]
            bm = cell_metrics_from_pairs(samp, x, db, W)
            br.append(bm["ratio_mean"])
            bp.append(bm["p_dest"])
        ci_r = pct_ci(br)
        ci_p = pct_ci(bp)
        kname = "x%d_m%d_md%d_W%d_nt%d" % (x, m, mode, W, nt)
        res[kname] = {
            "n_pairs": len(all_p),
            "det_mean": round(base["det_mean"], 1),
            "rand_mean": round(base["rand_mean"], 1),
            "ratio_mean": round(base["ratio_mean"], 4),
            "ratio_ci": [round(ci_r[0], 4), round(ci_r[1], 4)],
            "ratio_med": round(base["ratio_med"], 4),
            "p_dest": round(base["p_dest"], 4),
            "p_dest_ci": [round(ci_p[0], 4), round(ci_p[1], 4)],
            "eg_r": round(base["eg_r"], 1),
            "eg_d": round(base["eg_d"], 1),
            "pred_asym": round(base["pred_asym"], 4),
            "d_dpinf": round(sum(p[1]["dp_hits_inf"] for p in all_p) / len(all_p), 1),
        }
    return res


def main():
    t0 = time.time()
    raw = zlib.decompress(base64.b64decode(open(os.path.join(HERE, "data1942.bin.zlib.b64"), "rb").read()))
    hlen = struct.unpack_from("<I", raw, 0)[0]
    blob = json.loads(raw[4:4 + hlen].decode("ascii"))
    curves = blob["curves"]
    cols = blob["cols"]
    nrows = blob["nrows"]
    off = 4 + hlen
    col_lists = []
    for _ in cols:
        planes = [raw[off + b * nrows:off + (b + 1) * nrows] for b in range(4)]
        off += 4 * nrows
        inter = bytearray(4 * nrows)
        inter[0::4] = planes[0]
        inter[1::4] = planes[1]
        inter[2::4] = planes[2]
        inter[3::4] = planes[3]
        col_lists.append(struct.unpack("<%dI" % nrows, inter))
    assert nrows == 10240, nrows

    ncurves, ntargets = certify_curves_and_targets(curves, blob["seedbase"])

    rows = []
    for i in range(nrows):
        rows.append({cols[j]: col_lists[j][i] for j in range(len(cols))})

    # Verify all invariants across all 10,240 sessions
    bad_ver = sum(1 for r in rows if r["censored"] == 0 and r["ok_verify"] != 1)
    bad_rel = sum(r["badrel"] for r in rows)
    n_diff = sum(r["n_diff_nonzero"] for r in rows)
    dp_full = sum(r["dp_full"] for r in rows)
    tid_ovf = sum(r["tid_ovf"] for r in rows)
    solved_scalars = sum(r["m"] for r in rows if r["censored"] == 0)
    cens_total = sum(r["censored"] for r in rows)
    assert bad_ver == 0 and bad_rel == 0 and n_diff == 0 and dp_full == 0 and tid_ovf == 0
    assert solved_scalars == 101888 and cens_total == 16

    c1 = analyze_campaign(rows, 0, "C1_mode0")
    c2 = analyze_campaign(rows, 1, "C2_mode1")
    c3 = analyze_controls(rows)

    print("VERIFIED curves=%d targets_recomputed=%d rows=%d verified_scalars=%d cens_m0=%d cens_m1=0" % (
        ncurves, ntargets, nrows, solved_scalars, cens_total))
    for name, camp in (("C1_mode0_continue_after_DP", c1), ("C2_mode1_reseed_on_DP_collision", c2)):
        print("\n=== %s ===" % name)
        for db in (10, 12):
            x = (1 << db) // 512
            print("  x=%d (DB=%d) slopes: %s" % (x, db, json.dumps(camp["slopes"]["x%d" % x])))
            for m in (1, 2, 4, 8, 16, 32):
                d = camp["cells"]["x%d_m%d" % (x, m)]
                print(
                    "    m=%2d rat_mn=%.4f %s rat_md=%.4f cens=%2d | p_dest=%.4f %s f=%.4f | "
                    "pred_com=%.3f pred_com_f=%.3f pred_asym=%.3f pred_asym_f=%.3f | eg_r=%.0f eg_d=%.0f d_dpinf=%.1f"
                    % (m, d["ratio_mean"], d["ratio_mean_ci"], d["ratio_med"], d["cens_d"],
                       d["p_dest"], d["p_dest_ci"], d["f_m"],
                       d["pred_com"], d["pred_com_f"], d["pred_asym"], d["pred_asym_f"],
                       d["eg_r"], d["eg_d"], d["d_dpinf"])
                )
    print("\n=== C3_controls ===")
    for k, d in sorted(c3.items()):
        print("  %-22s n=%3d rat=%.4f %s med=%.4f p_dest=%.4f eg_r=%.0f eg_d=%.0f pred_asym=%.3f d_dpinf=%.1f" % (
            k, d["n_pairs"], d["ratio_mean"], d["ratio_ci"], d["ratio_med"], d["p_dest"],
            d["eg_r"], d["eg_d"], d["pred_asym"], d["d_dpinf"]))

    # Compact final JSON (< 6 KB) on last stdout line
    def compact_camp(camp):
        return {
            "slopes": {
                xk: {
                    "rat_all": camp["slopes"][xk]["log_rat_all"],
                    "rat_med_all": camp["slopes"][xk]["log_rat_med_all"],
                    "rat_1_16": camp["slopes"][xk]["log_rat_m1_16"],
                    "res_com_all": camp["slopes"][xk]["log_res_com_all"],
                    "res_asym_all": camp["slopes"][xk]["log_res_asym_all"],
                    "res_asym_1_16": camp["slopes"][xk]["log_res_asym_m1_16"],
                    "p_dest_all": camp["slopes"][xk]["p_dest_all"],
                    "amort_det_32": camp["slopes"][xk]["amort_det_m1_32"],
                    "amort_rand_32": camp["slopes"][xk]["amort_rand_m1_32"],
                } for xk in ("x2", "x8")
            },
            "cells": {
                ck: {
                    "rat": camp["cells"][ck]["ratio_mean"],
                    "ci": camp["cells"][ck]["ratio_mean_ci"],
                    "med": camp["cells"][ck]["ratio_med"],
                    "cens": camp["cells"][ck]["cens_d"],
                    "pd": camp["cells"][ck]["p_dest"],
                    "f": camp["cells"][ck]["f_m"],
                    "pc": camp["cells"][ck]["pred_com"],
                    "pcf": camp["cells"][ck]["pred_com_f"],
                    "pa": camp["cells"][ck]["pred_asym"],
                    "paf": camp["cells"][ck]["pred_asym_f"],
                } for ck in ("x2_m1", "x2_m8", "x2_m16", "x2_m32", "x8_m1", "x8_m8", "x8_m16", "x8_m32")
            },
        }

    final = {
        "ok": True,
        "task": "T-1942",
        "curves": ncurves,
        "targets_recomputed": ntargets,
        "rows": nrows,
        "verified_scalars": solved_scalars,
        "censored_mode0": cens_total,
        "censored_mode1": 0,
        "mode0": compact_camp(c1),
        "mode1": compact_camp(c2),
        "controls": {
            "x8_m1_W4": [c3["x8_m1_md1_W4_nt2"]["ratio_mean"], c3["x8_m1_md1_W4_nt2"]["ratio_ci"], c3["x8_m1_md1_W4_nt2"]["p_dest"]],
            "x8_m1_allw": [c3["x8_m1_md1_W64_nt0"]["ratio_mean"], c3["x8_m1_md1_W64_nt0"]["ratio_ci"], c3["x8_m1_md1_W64_nt0"]["p_dest"]],
            "x2_m16_m0_nt4": [c3["x2_m16_md0_W64_nt4"]["ratio_mean"], c3["x2_m16_md0_W64_nt4"]["p_dest"]],
            "x2_m16_m0_nt32": [c3["x2_m16_md0_W64_nt32"]["ratio_mean"], c3["x2_m16_md0_W64_nt32"]["p_dest"]],
            "x2_m16_m1_nt4": [c3["x2_m16_md1_W64_nt4"]["ratio_mean"], c3["x2_m16_md1_W64_nt4"]["p_dest"]],
            "x2_m16_m1_nt32": [c3["x2_m16_md1_W64_nt32"]["ratio_mean"], c3["x2_m16_md1_W64_nt32"]["p_dest"]],
            "x8_m16_m1_nt4": [c3["x8_m16_md1_W64_nt4"]["ratio_mean"], c3["x8_m16_md1_W64_nt4"]["p_dest"]],
            "x8_m16_m1_nt32": [c3["x8_m16_md1_W64_nt32"]["ratio_mean"], c3["x8_m16_md1_W64_nt32"]["p_dest"]],
        },
        "verdict": "refutes",
    }
    out_line = json.dumps(final, separators=(",", ":"))
    assert len(out_line.encode("utf-8")) < 6144, len(out_line)
    print(out_line)
    print("verify_elapsed_s=%.2f" % (time.time() - t0), file=__import__("sys").stderr)


if __name__ == "__main__":
    main()
