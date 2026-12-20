#!/usr/bin/env python3
"""Independent Python 3 stdlib verifier for T-2145:
Calibrated m-ladder of the ratio-residual log-x slope (m in {1,2,4,8,16}, DB in {14,16,18}).

Independently certifies all 30 44-bit curves (20 S-02699 calibration + 10 fresh), checks all 480
public targets Q = [n]P, verifies 6,720/6,720 recovered scalars via [k_rec]P == Q, replays 4x1024-step
exact Python-vs-Rust walk traces, checks the S-02699 m=16 calibration gate, and recomputes all 30
primary cells, ratio-residual slopes beta(m), per-curve signs, paired slope differences beta(m)-beta(16),
absolute random/det slopes, curve-cluster 95% bootstrap CIs, and the pre-registered verdict.
"""
import base64
import hashlib
import json
import lzma
import math
import random
import struct
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FREEZE_PATH = HERE / "freeze_t2145.json"
DATA_PATH = HERE / "data_t2145.lzma.b85"

MASK64 = (1 << 64) - 1
C_CONST = math.sqrt(math.pi / 4.0)
W_WALK = 64
J_JUMP = 256
B_BOOT = 4000
BOOT_SEED = 21452026

S02699_COST = {
    (14, 2): 3.861, (14, 1): 20.419,
    (16, 2): 4.815, (16, 1): 39.616,
    (18, 2): 6.524, (18, 1): 83.461,
}
S02699_SLOPE_CI = {
    "rand_eg": (-0.03701, 0.03400),
    "rand_lit": (-0.02175, 0.04926),
    "det_eg": (-0.11053, -0.05844),
    "ratio_res": (0.03628, 0.12993),
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p, a):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def mix64(z: int) -> int:
    z = (z + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


class SM64:
    def __init__(self, s: int):
        self.s = s & MASK64

    def next_u64(self) -> int:
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64


def replay_trace(c, ti: int, m: int, db: int, em: int, seed: int, steps: int) -> int:
    p, a_c, r = c["p"], c["a"], c["r"]
    P = (c["px"], c["py"])
    Q = (c["qs"][ti][0], c["qs"][ti][1])
    half = (p - 1) // 2
    tab_rng = SM64(mix64(seed ^ 0x517CC1B727220A95))
    start_rng = SM64(mix64(seed ^ 0xA5A5A5A55A5A5A5A))
    esc_rng = SM64(mix64(seed ^ 0x123456789ABCDEF0))
    jumps = []
    for _ in range(m):
        for _ in range(J_JUMP):
            while True:
                ca = 1 + tab_rng.next_u64() % (r - 1)
                cb = 1 + tab_rng.next_u64() % (r - 1)
                pt = ec_add(ec_mul(ca, P, p, a_c), ec_mul(cb, Q, p, a_c), p, a_c)
                if pt is not None:
                    jumps.append((pt[0], pt[1], ca, cb))
                    break

    def spawn(rng):
        while True:
            a0 = 1 + rng.next_u64() % (r - 1)
            b0 = 1 + rng.next_u64() % (r - 1)
            pt = ec_add(ec_mul(a0, P, p, a_c), ec_mul(b0, Q, p, a_c), p, a_c)
            if pt is not None:
                x, y = pt
                if y > half:
                    return x, p - y, (-a0) % r, (-b0) % r
                return x, y, a0, b0

    wx, wy, wa, wb = [], [], [], []
    hist, hpos, hlen, pend, age = [], [], [], [], []
    for _ in range(W_WALK):
        x, y, a0, b0 = spawn(start_rng)
        wx.append(x); wy.append(y); wa.append(a0); wb.append(b0)
        h = [MASK64] * 16; h[0] = x
        hist.append(h); hpos.append(1); hlen.append(1); pend.append(False); age.append(0)

    adds = 0
    txor = 0
    dp_mask = (1 << db) - 1
    cap = 40 << db
    rand_m = em == 1
    while adds < steps:
        jidx = []
        for w in range(W_WALK):
            base = mix64(wx[w]) & 255
            if pend[w]:
                pend[w] = False
                i = (base + 1 + (esc_rng.next_u64() % 255)) & 255 if rand_m else (base + 1) & 255
            else:
                i = base
            jidx.append((w % m) * J_JUMP + i)
        for w in range(W_WALK):
            adds += 1
            jx, jy, ja, jb = jumps[jidx[w]]
            pt = ec_add((wx[w], wy[w]), (jx, jy), p, a_c)
            if pt is None:
                x, y, a0, b0 = spawn(esc_rng)
                wx[w], wy[w], wa[w], wb[w] = x, y, a0, b0
                hist[w] = [MASK64] * 16; hist[w][0] = x; hpos[w] = 1; hlen[w] = 1; pend[w] = False; age[w] = 0
                continue
            ea = (wa[w] + ja) % r
            eb = (wb[w] + jb) % r
            nx, ny = pt
            if ny > half:
                ny = p - ny
                ea = (-ea) % r
                eb = (-eb) % r
            wx[w], wy[w], wa[w], wb[w] = nx, ny, ea, eb
            age[w] += 1
            txor = (((txor << 7) | (txor >> 57)) & MASK64) ^ nx ^ ((adds << 1) & MASK64)
            if adds >= steps:
                return txor
            if (nx & dp_mask) == 0:
                age[w] = 0
            hp, hl = hpos[w], hlen[w]
            lag = 0
            for l in range(2, min(hl, 16) + 1):
                if hist[w][(hp + 16 - l) & 15] == nx:
                    lag = l
                    break
            hist[w][hp & 15] = nx
            hpos[w] = (hp + 1) & 15
            if hl < 16:
                hlen[w] = hl + 1
            if 2 <= lag <= 4:
                pend[w] = True
            if age[w] >= cap:
                x, y, a0, b0 = spawn(esc_rng)
                wx[w], wy[w], wa[w], wb[w] = x, y, a0, b0
                hist[w] = [MASK64] * 16; hist[w][0] = x; hpos[w] = 1; hlen[w] = 1; pend[w] = False; age[w] = 0
    return txor


def pct(vals, q: float) -> float:
    s = sorted(vals)
    pos = (len(s) - 1) * q
    lo = int(pos)
    hi = math.ceil(pos)
    return s[lo] if lo == hi else s[lo] + (s[hi] - s[lo]) * (pos - lo)


def ols_slope(xs, ys) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def certify_curves(curves):
    """Certify every curve and public target Q = [n]P; return dict mapping (ci, ti) -> expected Q."""
    q_cache = {}
    for ci, c in enumerate(curves):
        p, a, b, r, px, py = c["p"], c["a"], c["b"], c["r"], c["px"], c["py"]
        assert (1 << 43) < p < (1 << 44) and (1 << 43) < r < (1 << 44)
        assert is_prime(p) and is_prime(r)
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert r * r > 16 * p
        assert (py * py - (pow(px, 3, p) + a * px + b)) % p == 0
        P = (px, py)
        assert ec_mul(r, P, p, a) is None
        assert len(c["ns"]) == 16 and len(c["qs"]) == 16
        for ti, (n, q_xy) in enumerate(zip(c["ns"], c["qs"])):
            assert 1 <= n < r
            Q = ec_mul(n, P, p, a)
            assert Q == (q_xy[0], q_xy[1])
            q_cache[(ci, ti)] = Q
    return q_cache


def main():
    t0 = time.perf_counter()
    f_bytes = FREEZE_PATH.read_bytes()
    d_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in f_bytes and b"\r" not in d_bytes
    freeze_sha = hashlib.sha256(f_bytes).hexdigest()
    data_sha = hashlib.sha256(d_bytes).hexdigest()
    freeze = json.loads(f_bytes.decode("utf-8"))

    cal_curves = freeze["cal_curves"]
    fresh_curves = freeze["fresh_curves"]
    assert len(cal_curves) == 20 and len(fresh_curves) == 10
    assert len({c["p"] for c in cal_curves} & {c["p"] for c in fresh_curves}) == 0

    cal_q = certify_curves(cal_curves)
    fresh_q = certify_curves(fresh_curves)

    # Replay 4 exact 1,024-step traces on fresh curves
    traces = freeze["traces"]
    for tr in traces:
        got = replay_trace(fresh_curves[tr["ci"]], tr["ti"], tr["m"], tr["db"], tr["em"], tr["seed"], tr["steps"])
        assert got == tr["trace_xor"], f"Trace mismatch: {got:#x} != {tr['trace_xor']:#x}"

    # Unpack 6,720 lossless binary per-solve rows
    raw = lzma.decompress(base64.b85decode(d_bytes.replace(b"\n", b"")))
    assert raw[:8] == b"T2145V1\0"
    n_cal, n_main = struct.unpack_from("<II", raw, 8)
    assert n_cal == 1920 and n_main == 4800
    n_tot = n_cal + n_main
    off = 16
    adds_col = struct.unpack_from(f"<{n_tot}Q", raw, off); off += 8 * n_tot
    esc_col = struct.unpack_from(f"<{n_tot}I", raw, off); off += 4 * n_tot
    cap_col = struct.unpack_from(f"<{n_tot}H", raw, off); off += 2 * n_tot
    k_col = struct.unpack_from(f"<{n_tot}Q", raw, off); off += 8 * n_tot
    assert off == len(raw)

    # Verify all 6,720 recovered scalars via k_rec == n and [k_rec]P == Q (cached EC mul per unique (set, ci, k_rec))
    ec_verified = {}
    def check_scalar(tag, curves, q_map, ci, ti, k_rec):
        c = curves[ci]
        assert k_rec == c["ns"][ti], f"k_rec != n at {(tag, ci, ti)}"
        key = (tag, ci, k_rec)
        if key not in ec_verified:
            ec_verified[key] = ec_mul(k_rec, (c["px"], c["py"]), c["p"], c["a"])
        assert ec_verified[key] == q_map[(ci, ti)], f"[k_rec]P != Q at {(tag, ci, ti)}"

    # Parse calibration block (1,920 rows: db in (14,16,18), em in (2,1), ci in 0..19, ti in 0..15)
    cal_sr = [math.sqrt(c["r"]) for c in cal_curves]
    cal_inv_sr = sum(1.0 / s for s in cal_sr) / 20.0
    cal_vc = {}  # (db, em) -> [20 curve means]
    cal_diag = {}  # (db, em) -> [adds_sum, esc_sum, cap_sum]
    idx = 0
    for db in (14, 16, 18):
        for em in (2, 1):
            c_means = []
            ta = te = tc = 0
            for ci in range(20):
                csum = 0.0
                for ti in range(16):
                    a_v, e_v, cap_v, k_v = adds_col[idx], esc_col[idx], cap_col[idx], k_col[idx]
                    idx += 1
                    check_scalar("cal", cal_curves, cal_q, ci, ti, k_v)
                    csum += a_v / cal_sr[ci]
                    ta += a_v; te += e_v; tc += cap_v
                c_means.append(csum / 16.0)
            cal_vc[(db, em)] = c_means
            cal_diag[(db, em)] = (ta, te, tc)

    # Parse primary 30-cell block (4,800 rows: m in (1,2,4,8,16), db in (14,16,18), em in (2,1), ci in 0..9, ti in 0..15)
    fr_sr = [math.sqrt(c["r"]) for c in fresh_curves]
    fr_inv_sr = sum(1.0 / s for s in fr_sr) / 10.0
    main_vc = {}   # (m, db, em) -> [10 curve means]
    main_diag = {} # (m, db, em) -> [adds_sum, esc_sum, cap_sum]
    for m in (1, 2, 4, 8, 16):
        for db in (14, 16, 18):
            for em in (2, 1):
                c_means = []
                ta = te = tc = 0
                for ci in range(10):
                    csum = 0.0
                    for ti in range(16):
                        a_v, e_v, cap_v, k_v = adds_col[idx], esc_col[idx], cap_col[idx], k_col[idx]
                        idx += 1
                        check_scalar("main", fresh_curves, fresh_q, ci, ti, k_v)
                        csum += a_v / fr_sr[ci]
                        ta += a_v; te += e_v; tc += cap_v
                    c_means.append(csum / 16.0)
                main_vc[(m, db, em)] = c_means
                main_diag[(m, db, em)] = (ta, te, tc)
    assert idx == n_tot

    # 1. Calibration gate summary
    xs = [math.log((2 ** db) / 512.0) for db in (14, 16, 18)]
    def pred_fn(m, db, em, inv_sr, lit=False):
        x = (2 ** db) / 512.0
        base = C_CONST * math.sqrt(m) * (math.sqrt(1.0 + x) if em == 1 else 1.0)
        return base if lit else base + W_WALK * (2 ** db) * inv_sr

    cal_mc = {k: sum(v) / 20.0 for k, v in cal_vc.items()}
    cal_cells_out = {}
    within_3pct_count = 0
    for db in (14, 16, 18):
        for em in (2, 1):
            k = (db, em)
            rc = S02699_COST[k]
            pct_d = 100.0 * (cal_mc[k] - rc) / rc
            if abs(pct_d) <= 3.0:
                within_3pct_count += 1
            ta, te, tc = cal_diag[k]
            cal_cells_out[f"DB{db}_{'det' if em == 2 else 'rand'}"] = {
                "cost": round(cal_mc[k], 3),
                "ref": rc,
                "pct_diff": round(pct_d, 2),
                "de_1e6": round(1e6 * te / ta, 1),
                "caps": tc,
            }

    cal_slopes = {
        "rand_eg": round(ols_slope(xs, [math.log(cal_mc[(db, 1)] / pred_fn(16, db, 1, cal_inv_sr, False)) for db in (14, 16, 18)]), 5),
        "rand_lit": round(ols_slope(xs, [math.log(cal_mc[(db, 1)] / pred_fn(16, db, 1, cal_inv_sr, True)) for db in (14, 16, 18)]), 5),
        "det_eg": round(ols_slope(xs, [math.log(cal_mc[(db, 2)] / pred_fn(16, db, 2, cal_inv_sr, False)) for db in (14, 16, 18)]), 5),
        "ratio_res": round(ols_slope(xs, [
            math.log((cal_mc[(db, 1)] / cal_mc[(db, 2)]) / (pred_fn(16, db, 1, cal_inv_sr) / pred_fn(16, db, 2, cal_inv_sr)))
            for db in (14, 16, 18)
        ]), 5),
    }
    cal_slopes_in_ci = all(S02699_SLOPE_CI[k][0] <= cal_slopes[k] <= S02699_SLOPE_CI[k][1] for k in S02699_SLOPE_CI)

    # 2. Primary 30-cell m-ladder analysis (10-curve cluster bootstrap, B=4000)
    main_mc = {k: sum(v) / 10.0 for k, v in main_vc.items()}
    rng = random.Random(BOOT_SEED)
    boot_idx = [[rng.randrange(10) for _ in range(10)] for _ in range(B_BOOT)]
    boot_mc = {
        k: [sum(v[i] for i in ix) / 10.0 for ix in boot_idx]
        for k, v in main_vc.items()
    }

    beta_ratio = {}
    beta_ratio_raw = {}
    beta_rand = {}
    beta_det = {}
    beta_ratio_boot = {}
    per_curve_pos = {}
    per_curve_med = {}

    for m in (1, 2, 4, 8, 16):
        pr_r = [pred_fn(m, db, 1, fr_inv_sr) for db in (14, 16, 18)]
        pr_d = [pred_fn(m, db, 2, fr_inv_sr) for db in (14, 16, 18)]
        comp = [r_p / d_p for r_p, d_p in zip(pr_r, pr_d)]

        # Point estimates
        yr = [math.log(main_mc[(m, db, 1)] / p) for db, p in zip((14, 16, 18), pr_r)]
        yd = [math.log(main_mc[(m, db, 2)] / p) for db, p in zip((14, 16, 18), pr_d)]
        yrat = [math.log((main_mc[(m, db, 1)] / main_mc[(m, db, 2)]) / c_p) for db, c_p in zip((14, 16, 18), comp)]

        sr_pt = ols_slope(xs, yr)
        sd_pt = ols_slope(xs, yd)
        srat_pt = ols_slope(xs, yrat)

        # Bootstrap CIs
        br, bd, brat = [], [], []
        for t in range(B_BOOT):
            mr_t = [boot_mc[(m, db, 1)][t] for db in (14, 16, 18)]
            md_t = [boot_mc[(m, db, 2)][t] for db in (14, 16, 18)]
            br.append(ols_slope(xs, [math.log(v / p) for v, p in zip(mr_t, pr_r)]))
            bd.append(ols_slope(xs, [math.log(v / p) for v, p in zip(md_t, pr_d)]))
            brat.append(ols_slope(xs, [math.log((vr / vd) / c_p) for vr, vd, c_p in zip(mr_t, md_t, comp)]))

        beta_ratio_boot[m] = brat
        beta_ratio_raw[m] = srat_pt
        beta_ratio[str(m)] = [round(srat_pt, 5), round(pct(brat, 0.025), 5), round(pct(brat, 0.975), 5)]
        beta_rand[str(m)] = [round(sr_pt, 5), round(pct(br, 0.025), 5), round(pct(br, 0.975), 5)]
        beta_det[str(m)] = [round(sd_pt, 5), round(pct(bd, 0.025), 5), round(pct(bd, 0.975), 5)]

        # Per-curve ratio-residual slopes
        c_slopes = []
        for ci in range(10):
            yc = [
                math.log((main_vc[(m, db, 1)][ci] / main_vc[(m, db, 2)][ci]) / c_p)
                for db, c_p in zip((14, 16, 18), comp)
            ]
            c_slopes.append(ols_slope(xs, yc))
        per_curve_pos[str(m)] = sum(1 for v in c_slopes if v > 0.0)
        per_curve_med[str(m)] = round(pct(c_slopes, 0.5), 5)

    # Paired slope differences beta(m) - beta(16)
    diffs = {}
    for m in (1, 2, 4, 8):
        pt = beta_ratio_raw[m] - beta_ratio_raw[16]
        bdiff = [a - b for a, b in zip(beta_ratio_boot[m], beta_ratio_boot[16])]
        diffs[f"m{m}_m16"] = [round(pt, 5), round(pct(bdiff, 0.025), 5), round(pct(bdiff, 0.975), 5)]

    # Pre-registered verdict rule on the primary m-ladder
    b_seq = [beta_ratio_raw[m] for m in (1, 2, 4, 8, 16)]
    monotone = all(b_seq[i] >= b_seq[i + 1] for i in range(4))
    d1_pos = diffs["m1_m16"][1] > 0.0
    d4_pos = diffs["m4_m16"][1] > 0.0
    if monotone and d1_pos and d4_pos:
        verdict = "supports"
    elif (not monotone) or ((not d1_pos) and (not d4_pos)):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    # Compact per-cell normalized cost summary (30 cells)
    main_costs = {
        f"m{m}_DB{db}_{'D' if em == 2 else 'R'}": round(main_mc[(m, db, em)], 3)
        for m in (1, 2, 4, 8, 16) for db in (14, 16, 18) for em in (2, 1)
    }

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2145",
        "freeze_sha256": freeze_sha,
        "data_sha256": data_sha,
        "curves_certified": 30,
        "targets_verified": 480,
        "cal_solves_verified": 1920,
        "main_solves_verified": 4800,
        "traces_verified_exact": len(traces),
        "cal_within_3pct_cells": within_3pct_count,
        "cal_slopes_in_ci": cal_slopes_in_ci,
        "cal_cells": cal_cells_out,
        "cal_slopes": cal_slopes,
        "beta_ratio": beta_ratio,
        "beta_rand": beta_rand,
        "beta_det": beta_det,
        "per_curve_pos": per_curve_pos,
        "per_curve_med": per_curve_med,
        "diffs_vs_m16": diffs,
        "rule": {"monotone": monotone, "d1_16_ci_gt0": d1_pos, "d4_16_ci_gt0": d4_pos},
        "verdict": verdict,
        "main_costs": main_costs,
        "main_total_caps": sum(v[2] for v in main_diag.values()),
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    js = json.dumps(out, sort_keys=True)
    assert len(js) < 6000, f"JSON too large: {len(js)} bytes"
    print(js)


if __name__ == "__main__":
    main()
