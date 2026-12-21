#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2113 (calibrated DB=18 A=2 negation-walk test)."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
C_NEG = math.sqrt(math.pi / 4.0)
W_WALK = 64
J_TAB = 256
PROMPT_LIT = {
    (16, 14, 1): 18.418, (64, 14, 1): 35.661, (16, 14, 0): 3.497, (64, 14, 0): 6.852,
    (16, 16, 1): 35.821, (64, 16, 1): 71.189, (16, 16, 0): 4.337, (64, 16, 0): 7.800,
}
ANCHOR_PUB = {
    (16, 14): 5.2889,
    (64, 14): 5.1979,
    (16, 16): 8.2276,
    (64, 16): 9.0167,
}

def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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

def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    res = None
    cur = P
    while k:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res

def certify_curves(curves, n_targets, require_general=True):
    seen_p = set()
    for c in curves:
        p, a, b, r, px, py = c[:6]
        targs = c[6:]
        assert len(targs) == n_targets
        assert p not in seen_p
        seen_p.add(p)
        assert p.bit_length() == 44 and r.bit_length() == 44
        assert is_prime(p) and is_prime(r)
        if require_general:
            assert a != 0 and b != 0
        assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
        assert r * r > 16 * p
        tr = p + 1 - r
        assert tr * tr <= 4 * p
        assert (py * py - (px * px * px + a * px + b)) % p == 0
        assert ec_mul(r, (px, py), a, p) is None
        assert len(set(targs)) == n_targets
        for n in targs:
            assert 2 <= n <= r - 2
            Q = ec_mul(n, (px, py), a, p)
            assert Q is not None and (Q[1] * Q[1] - (Q[0] ** 3 + a * Q[0] + b)) % p == 0
    return seen_p

def u48(buf, off):
    return int.from_bytes(buf[off:off + 6], "little")

def unpack_row(buf, off):
    adds = u48(buf, off)
    esc, cap_r, use_h, dp_h, l516 = struct.unpack_from("<IHHII", buf, off + 6)
    return adds, esc, cap_r, use_h, dp_h, l516

def ols_slope(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den

def main():
    t0 = time.monotonic()
    with open("calib_pack.b64") as f:
        cb64 = f.read().strip()
    with open("fresh_pack.b64") as f:
        fb64 = f.read().strip()
    c_raw = zlib.decompress(base64.b64decode(cb64))
    f_raw = zlib.decompress(base64.b64decode(fb64))
    c_sha = hashlib.sha256(c_raw).hexdigest()
    f_sha = hashlib.sha256(f_raw).hexdigest()

    assert c_raw[:8] == b"T2113C1\0"
    assert f_raw[:8] == b"T2113F1\0"

    # Unpack & certify 20 S-02649 curves (8 targets)
    pos = 8
    c_curves = []
    for _ in range(20):
        vals = [u48(c_raw, pos + 6 * k) for k in range(14)]
        c_curves.append(vals)
        pos += 84
    c_ps = certify_curves(c_curves, 8, require_general=True)

    # S-02649 verified curve sums (20 x 8 cells, 5 bytes LE each)
    s2649_sums = {}
    c_keys = [(m, db, em) for m in (16, 64) for db in (14, 16) for em in (0, 1)]
    for ci in range(20):
        for key in c_keys:
            s2649_sums[(ci, key)] = int.from_bytes(c_raw[pos:pos + 5], "little")
            pos += 5

    # Calibration flags (1280 bits = 160 bytes)
    c_flags = c_raw[pos:pos + 160]
    pos += 160
    assert sum(bin(b).count("1") for b in c_flags) == 1280

    # Calibration per-row records (1280 x 22 bytes)
    c_rows = {}
    for ci in range(20):
        for ti in range(8):
            for key in c_keys:
                c_rows[(ci, ti, key)] = unpack_row(c_raw, pos)
                pos += 22
    assert pos == len(c_raw), f"calib tail {pos} != {len(c_raw)}"

    # Unpack & certify 8 fresh curves (20 targets)
    pos = 8
    f_curves = []
    for _ in range(8):
        vals = [u48(f_raw, pos + 6 * k) for k in range(26)]
        f_curves.append(vals)
        pos += 156
    f_ps = certify_curves(f_curves, 20, require_general=True)
    assert c_ps.isdisjoint(f_ps), "fresh curves overlap S-02649!"

    # Fresh flags (1920 bits = 240 bytes)
    f_flags = f_raw[pos:pos + 240]
    pos += 240
    assert sum(bin(b).count("1") for b in f_flags) == 1920

    # Fresh per-row records (1920 x 22 bytes)
    f_keys = [(m, db, em) for m in (16, 64) for db in (14, 16, 18) for em in (0, 1)]
    f_rows = {}
    for ci in range(8):
        for ti in range(20):
            for key in f_keys:
                f_rows[(ci, ti, key)] = unpack_row(f_raw, pos)
                pos += 22
    assert pos == len(f_raw), f"fresh tail {pos} != {len(f_raw)}"

    # Calibration comparison vs verified S-02649 and literal prompt numbers
    calib_cells = {}
    prompt_ratios = []
    diffs_pct = []
    max_abs_z = 0.0
    for key in c_keys:
        m, db, em = key
        ours_vals = []
        s_vals = []
        cap_tot = 0
        esc_tot = 0
        adds_tot = 0
        for ci in range(20):
            sr = math.sqrt(c_curves[ci][3])
            s_vals.append(s2649_sums[(ci, key)] / (8.0 * sr))
            for ti in range(8):
                adds, esc, cap_r, use_h, dp_h, l516 = c_rows[(ci, ti, key)]
                ours_vals.append(adds / sr)
                cap_tot += cap_r
                esc_tot += esc
                adds_tot += adds
        mc = sum(ours_vals) / len(ours_vals)
        sd_o = (sum((v - mc) ** 2 for v in ours_vals) / (len(ours_vals) - 1)) ** 0.5
        se_o = sd_o / math.sqrt(len(ours_vals))
        ms = sum(s_vals) / len(s_vals)
        sd_s = (sum((v - ms) ** 2 for v in s_vals) / 19.0) ** 0.5
        se_s = sd_s / math.sqrt(20.0)
        z = (mc - ms) / math.sqrt(se_o ** 2 + se_s ** 2)
        dpct = (mc / ms - 1.0) * 100.0
        diffs_pct.append(dpct)
        max_abs_z = max(max_abs_z, abs(z))
        prompt_ratios.append(PROMPT_LIT[key] / ms)
        calib_cells[f"{m}_{db}_{em}"] = {
            "ours": round(mc, 3), "se": round(se_o, 3),
            "s2649": round(ms, 3), "diff_pct": round(dpct, 2),
            "z": round(z, 2), "cap": cap_tot,
            "esc_m": round(esc_tot / adds_tot * 1e6, 1),
        }

    calib_anchors = {}
    for (m, db), pub in ANCHOR_PUB.items():
        r_meas = calib_cells[f"{m}_{db}_1"]["ours"] / calib_cells[f"{m}_{db}_0"]["ours"]
        calib_anchors[f"{m}_{db}"] = {
            "ours": round(r_meas, 4), "s2649": pub,
            "diff_pct": round((r_meas / pub - 1.0) * 100.0, 2),
        }

    # Fresh 12-cell statistics (cluster sums per curve)
    cluster_cost = {}
    cluster_eg = {}
    fresh_cells = {}
    for key in f_keys:
        m, db, em = key
        x = (1 << db) / (2.0 * J_TAB)
        c_costs = []
        c_egs = []
        all_costs = []
        cap_tot = 0
        rows_cap = 0
        esc_tot = 0
        adds_tot = 0
        use_tot = 0
        l5_tot = 0
        for ci in range(8):
            sr = math.sqrt(f_curves[ci][3])
            eg_c = W_WALK * (1 << db) / sr
            c_egs.append(eg_c)
            t_sum = 0.0
            for ti in range(20):
                adds, esc, cap_r, use_h, dp_h, l516 = f_rows[(ci, ti, key)]
                v = adds / sr
                t_sum += v
                all_costs.append(v)
                cap_tot += cap_r
                if cap_r > 0:
                    rows_cap += 1
                esc_tot += esc
                adds_tot += adds
                use_tot += use_h
                l5_tot += l516
            c_costs.append(t_sum / 20.0)
        cluster_cost[key] = c_costs
        cluster_eg[key] = c_egs
        mc = sum(c_costs) / 8.0
        meg = sum(c_egs) / 8.0
        sd = (sum((v - mc) ** 2 for v in all_costs) / (len(all_costs) - 1)) ** 0.5
        se = sd / math.sqrt(len(all_costs))
        pred_eg = C_NEG * math.sqrt(m) * (math.sqrt(1.0 + x) if em == 1 else 1.0) + meg
        pred_lit = C_NEG * math.sqrt(m) * (math.sqrt(1.0 + x) if em == 1 else 1.0)
        fresh_cells[f"{m}_{db}_{em}"] = {
            "x": int(x), "cost": round(mc, 3), "se": round(se, 3),
            "eg": round(meg, 3), "eg_sh": round(meg / mc, 4),
            "pred": round(pred_eg, 3),
            "res_eg": round(math.log(mc / pred_eg), 4),
            "res_lit": round(math.log(mc / pred_lit), 4),
            "esc_m": round(esc_tot / adds_tot * 1e6, 1),
            "cap": cap_tot, "rows_cap": rows_cap, "use_dp": use_tot,
            "l516": l5_tot,
        }

    # Curve-cluster bootstrap (B=5000, deterministic seed)
    rng = random.Random(0x5432313133)
    B = 5000
    boots = [[rng.randrange(8) for _ in range(8)] for _ in range(B)]

    def pct_ci(vals):
        sv = sorted(vals)
        lo = sv[int(0.025 * B)]
        hi = sv[int(0.975 * B)]
        return [round(lo, 5), round(hi, 5)]

    def res_of(idx_list, m, db, em, lit=False):
        mc = sum(cluster_cost[(m, db, em)][i] for i in idx_list) / 8.0
        meg = sum(cluster_eg[(m, db, em)][i] for i in idx_list) / 8.0
        x = (1 << db) / (2.0 * J_TAB)
        pred = C_NEG * math.sqrt(m) * (math.sqrt(1.0 + x) if em == 1 else 1.0) + (0.0 if lit else meg)
        return math.log(mc / pred)

    logx = [math.log((1 << db) / (2.0 * J_TAB)) for db in (14, 16, 18)]
    mean_lx = sum(logx) / 3.0
    lx_c = [u - mean_lx for u in logx]
    all_idx = list(range(8))

    slopes = {}
    for m in (64, 16):
        for em, ename in ((1, "rand"), (0, "det")):
            for lit, lname in ((False, "eg"), (True, "lit")):
                if em == 0 and lit:
                    continue
                ys = [res_of(all_idx, m, db, em, lit) for db in (14, 16, 18)]
                pt = ols_slope(logx, ys)
                bs = [ols_slope(logx, [res_of(b, m, db, em, lit) for db in (14, 16, 18)]) for b in boots]
                slopes[f"{m}_{ename}_{lname}"] = [round(pt, 5), pct_ci(bs)]

    # Pooled m-centered random slopes across m in {16, 64}, x in {32, 128, 512}
    for lit, lname in ((False, "eg"), (True, "lit")):
        def pooled_slope(idx_list):
            num = 0.0
            den = 0.0
            for m in (16, 64):
                ys = [res_of(idx_list, m, db, 1, lit) for db in (14, 16, 18)]
                my = sum(ys) / 3.0
                for u, y in zip(lx_c, ys):
                    num += u * (y - my)
                    den += u * u
            return num / den
        pt = pooled_slope(all_idx)
        bs = [pooled_slope(b) for b in boots]
        slopes[f"pool_rand_{lname}"] = [round(pt, 5), pct_ci(bs)]

    # Paired random/det ratios
    pairs = {}
    for m in (64, 16):
        for db in (14, 16, 18):
            x = (1 << db) / (2.0 * J_TAB)
            r_pt = (sum(cluster_cost[(m, db, 1)]) / 8.0) / (sum(cluster_cost[(m, db, 0)]) / 8.0)
            bs = [
                (sum(cluster_cost[(m, db, 1)][i] for i in b)) /
                (sum(cluster_cost[(m, db, 0)][i] for i in b))
                for b in boots
            ]
            ci = pct_ci(bs)
            meg = sum(cluster_eg[(m, db, 1)]) / 8.0
            det_p = C_NEG * math.sqrt(m) + meg
            comp_p = C_NEG * math.sqrt(m) * math.sqrt(1.0 + x) + meg
            sat_p = C_NEG * max(math.sqrt(m), math.sqrt(1.0 + x)) + meg
            rc = comp_p / det_p
            rs = sat_p / det_p
            pairs[f"{m}_{int(x)}"] = {
                "r": round(r_pt, 4), "ci": [round(ci[0], 4), round(ci[1], 4)],
                "comp": round(rc, 4), "sat": round(rs, 4),
                "c_in": ci[0] <= rc <= ci[1], "s_in": ci[0] <= rs <= ci[1],
            }

    # Verdict under task rule on primary pooled & fixed-m random slopes
    def classify_ci(ci):
        if ci[0] <= 0.0 <= ci[1]:
            return "saturating_intercept"
        if ci[1] < 0.0:
            return "leading_term_defect"
        return "positive_slope"

    v_pool = classify_ci(slopes["pool_rand_eg"][1])
    v_64 = classify_ci(slopes["64_rand_eg"][1])
    v_16 = classify_ci(slopes["16_rand_eg"][1])

    out = {
        "task": "T-2113",
        "ok": True,
        "sha_calib": c_sha[:16],
        "sha_fresh": f_sha[:16],
        "calib_runs": 1280,
        "fresh_runs": 1920,
        "curves_cert": [20, 8],
        "targets_cert": [160, 160],
        "k_eq_n": [1280, 1920],
        "prompt_lit_ratio_range": [round(min(prompt_ratios), 4), round(max(prompt_ratios), 4)],
        "calib_mean_diff_pct": round(sum(diffs_pct) / len(diffs_pct), 2),
        "calib_max_abs_diff_pct": round(max(abs(d) for d in diffs_pct), 2),
        "calib_max_abs_z": round(max_abs_z, 2),
        "calib_cells": calib_cells,
        "calib_anchors": calib_anchors,
        "fresh_cells": fresh_cells,
        "slopes": slopes,
        "pairs": pairs,
        "verdict_pool": v_pool,
        "verdict_m64": v_64,
        "verdict_m16": v_16,
        "verify_s": round(time.monotonic() - t0, 3),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)} bytes"
    print(f"T-2113 verified in {out['verify_s']}s | calib mean_diff={out['calib_mean_diff_pct']:+.2f}% max|z|={out['calib_max_abs_z']} | pool_slope={slopes['pool_rand_eg']} m64={slopes['64_rand_eg']} m16={slopes['16_rand_eg']}")
    print("ECDLP_RESULT_JSON=" + js)

if __name__ == "__main__":
    main()
