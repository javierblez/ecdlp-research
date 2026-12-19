#!/usr/bin/env python3
"""Stdlib verifier and re-analysis for T-1956 index+1 escape trap data.

Certifies the 20 fresh 44-bit j=0 curves, decodes the 6000 packed scalar
G6 class-walk rows (20 curves x J in {64,128,256} x 20 tables x 5 starts,
4e6 additions per run), recomputes A_eff = additions/(J*lag2), labels,
J-scaling exponents, repeat-start flips and table count overdispersion, and
prints the compact ECDLP_RESULT_JSON line last.
"""
import base64
import gzip
import json
import math
import pathlib
import statistics
import struct
import sys

HERE = pathlib.Path(__file__).resolve().parent
JS = [64, 128, 256]
STEPS = 4_000_000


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
    return (x3, (lam * (x1 - x3) - y1) % p)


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


def certify(curves):
    assert len(curves) == 20
    for c in curves:
        p, b, r = c["p"], c["b"], c["r"]
        beta, lam = c["beta"], c["lambda"]
        px, py = c["P"]
        assert is_prime(p) and is_prime(r)
        assert p.bit_length() == 44 and r.bit_length() == 44 and p % 3 == 1
        assert beta % p != 1 and lam % r != 1
        assert (beta * beta + beta + 1) % p == 0
        assert (lam * lam + lam + 1) % r == 0
        assert (py * py - (px * px * px + b)) % p == 0
        P = (px, py)
        assert ec_mul(r, P, p) is None
        assert ec_mul(lam, P, p) == (beta * px % p, py)
        assert ec_mul(lam * lam % r, P, p) == (beta * beta % p * px % p, py)


def decode_rows(path):
    raw = gzip.decompress(base64.b64decode(path.read_bytes()))
    assert len(raw) == 6000 * 12, len(raw)
    rows = []
    seen = set()
    for off in range(0, len(raw), 12):
        sid, cu, jc, tb, lag2, esc = struct.unpack_from("<BBBBII", raw, off)
        assert sid < 5 and cu < 20 and jc < 3 and tb < 20
        assert (sid, cu, jc, tb) not in seen
        seen.add((sid, cu, jc, tb))
        J = JS[jc]
        a_eff = STEPS / (J * lag2) if lag2 > 0 else 999.0
        rows.append({
            "start": sid, "curve": cu, "J": J, "table": tb,
            "lag2": lag2, "escapes": esc, "a_eff": a_eff,
            "degraded": 1 if a_eff < 5.0 else 0,
            "strong": 1 if a_eff < 0.5 else 0,
        })
    assert len(seen) == 6000
    return rows


def decode_detect(path):
    raw = gzip.decompress(base64.b64decode(path.read_bytes()))
    assert len(raw) == 6000 * 9, len(raw)
    out = {}
    for off in range(0, len(raw), 9):
        sid, cu, jc, tb, per, at = struct.unpack_from("<BBBBBI", raw, off)
        key = (sid, cu, JS[jc], tb)
        assert key not in out and 0 <= per <= 12
        out[key] = (per, at)
    assert len(out) == 6000
    return out


def ols_loglog(xs, ys):
    lx = [math.log(v) for v in xs]
    ly = [math.log(v) for v in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


def main():
    curves = json.loads((HERE / "curves44.json").read_text(encoding="utf-8"))["curves"]
    certify(curves)
    rows = decode_rows(HERE / "rows1956.bin.gz.b64")
    det = decode_detect(HERE / "detect1956.bin.gz.b64")
    for r in rows:
        per, at = det[(r["start"], r["curve"], r["J"], r["table"])]
        r["period"] = per
        r["detected"] = 1 if per > 0 else 0
        r["at_step"] = at
    by = {(J, cu, tb): {} for J in JS for cu in range(20) for tb in range(20)}
    for r in rows:
        by[(r["J"], r["curve"], r["table"])][r["start"]] = r
    for k, v in by.items():
        assert len(v) == 5 and set(v) == {0, 1, 2, 3, 4}

    per_J = []
    for J in JS:
        keys = [(J, cu, tb) for cu in range(20) for tb in range(20)]
        s0 = [by[k][0] for k in keys]
        allr = [by[k][s] for k in keys for s in range(5)]
        obs_hist = [0] * 6
        for k in keys:
            obs_hist[sum(by[k][s]["degraded"] for s in range(5))] += 1
        start0_deg = sum(x["degraded"] for x in s0)
        start0_strong = sum(x["strong"] for x in s0)
        pooled_deg = sum(x["degraded"] for x in allr)
        pooled_strong = sum(x["strong"] for x in allr)
        deg0 = [k for k in keys if by[k][0]["degraded"] == 1]
        clean0 = [k for k in keys if by[k][0]["degraded"] == 0]
        flip = sum(1 for k in deg0 if any(by[k][s]["degraded"] == 0 for s in range(5)))
        gain = sum(1 for k in clean0 if any(by[k][s]["degraded"] == 1 for s in range(5)))
        strong0 = [k for k in keys if by[k][0]["strong"] == 1]
        sflip = sum(1 for k in strong0 if any(by[k][s]["degraded"] == 0 for s in range(5)))
        curve_rates = []
        for cu in range(20):
            kk = [(J, cu, tb) for tb in range(20)]
            curve_rates.append(sum(by[k][s]["degraded"] for k in kk for s in range(5)) / 100.0)
        per_J.append({
            "J": J,
            "start0_n": 400, "start0_degraded": start0_deg,
            "start0_rate": start0_deg / 400.0,
            "start0_strong": start0_strong, "start0_strong_rate": start0_strong / 400.0,
            "pooled_n": 2000, "pooled_degraded": pooled_deg,
            "pooled_rate": pooled_deg / 2000.0,
            "pooled_strong": pooled_strong, "pooled_strong_rate": pooled_strong / 2000.0,
            "count_hist_0_to_5": obs_hist,
            "always_trapped_tables": obs_hist[5],
            "never_trapped_tables": obs_hist[0],
            "start0_deg": len(deg0), "start0_deg_flip_to_clean": flip,
            "start0_clean": len(clean0), "start0_clean_gain_trapped": gain,
            "start0_strong": len(strong0), "start0_strong_become_clean": sflip,
            "curve_pooled_rate_min": min(curve_rates),
            "curve_pooled_rate_median": statistics.median(curve_rates),
            "curve_pooled_rate_max": max(curve_rates),
        })


    def det_stats(J, only_start0):
        rr = [r for r in rows if r["J"] == J and (not only_start0 or r["start"] == 0)]
        tp = sum(1 for r in rr if r["degraded"] == 1 and r["detected"] == 1)
        fn = sum(1 for r in rr if r["degraded"] == 1 and r["detected"] == 0)
        fp = sum(1 for r in rr if r["degraded"] == 0 and r["detected"] == 1)
        tn = sum(1 for r in rr if r["degraded"] == 0 and r["detected"] == 0)
        stp = sum(1 for r in rr if r["strong"] == 1 and r["detected"] == 1)
        sfn = sum(1 for r in rr if r["strong"] == 1 and r["detected"] == 0)
        fnv = [r["a_eff"] for r in rr if r["degraded"] == 1 and r["detected"] == 0]
        tp_per = {}
        fp_per = {}
        for r in rr:
            if r["detected"] == 1:
                d = tp_per if r["degraded"] == 1 else fp_per
                key = str(r["period"])
                d[key] = d.get(key, 0) + 1
        return {
            "n": len(rr), "TP": tp, "FN": fn, "FP": fp, "TN": tn,
            "TPR": tp / (tp + fn) if tp + fn else None,
            "FPR": fp / (fp + tn) if fp + tn else None,
            "precision": tp / (tp + fp) if tp + fp else None,
            "strong_TP": stp, "strong_FN": sfn, "strong_total": stp + sfn,
            "strong_recall": stp / (stp + sfn) if stp + sfn else None,
            "FN_A_eff_min": min(fnv) if fnv else None,
            "FN_A_eff_max": max(fnv) if fnv else None,
            "TP_periods": tp_per, "FP_periods": fp_per,
        }

    full_det = {}
    for J in JS:
        full_det["J%d_start0" % J] = det_stats(J, True)
        full_det["J%d_all" % J] = det_stats(J, False)

    pooled_strong_rates = [x["pooled_strong_rate"] for x in per_J]
    pooled_all_rates = [x["pooled_rate"] for x in per_J]
    start0_strong_rates = [x["start0_strong_rate"] for x in per_J]
    slope_pooled_strong = ols_loglog(JS, pooled_strong_rates)
    slope_pooled_all = ols_loglog(JS, pooled_all_rates)
    slope_start0_strong = ols_loglog(JS, start0_strong_rates)
    # Ratios across consecutive Js for the factor-2 scaling criterion.
    ratios_strong = [pooled_strong_rates[0] / pooled_strong_rates[1], pooled_strong_rates[1] / pooled_strong_rates[2]]
    ratios_all = [pooled_all_rates[0] / pooled_all_rates[1], pooled_all_rates[1] / pooled_all_rates[2]]
    per_J_map = {str(x["J"]): x for x in per_J}

    expected = {
        "ok": True,
        "task": "T-1956",
        "curves_certified": 20,
        "rows": 6000,
        "runs_per_table": 5,
        "tables_per_J": 400,
        "start0_runs": 1200,
        "pooled_runs": 6000,
        "start0_J64_degraded": per_J_map["64"]["start0_degraded"],
        "start0_J128_degraded": per_J_map["128"]["start0_degraded"],
        "start0_J256_degraded": per_J_map["256"]["start0_degraded"],
        "start0_J64_flip_to_clean": per_J_map["64"]["start0_deg_flip_to_clean"],
        "start0_J64_strong_become_clean": per_J_map["64"]["start0_strong_become_clean"],
        "pooled_J64_rate": round(per_J_map["64"]["pooled_rate"], 5),
        "pooled_J128_rate": round(per_J_map["128"]["pooled_rate"], 5),
        "pooled_J256_rate": round(per_J_map["256"]["pooled_rate"], 5),
        "pooled_all_slope": round(slope_pooled_all, 5),
        "pooled_J64_strong": per_J_map["64"]["pooled_strong"],
        "pooled_J128_strong": per_J_map["128"]["pooled_strong"],
        "pooled_J256_strong": per_J_map["256"]["pooled_strong"],
        "pooled_strong_slope": round(slope_pooled_strong, 5),
        "start0_strong_slope": round(slope_start0_strong, 5),
        "always_trapped_J64": per_J_map["64"]["always_trapped_tables"],
        "always_trapped_J128": per_J_map["128"]["always_trapped_tables"],
        "always_trapped_J256": per_J_map["256"]["always_trapped_tables"],
        "full_det_J64_start0_TP": full_det["J64_start0"]["TP"],
        "full_det_J64_start0_FN": full_det["J64_start0"]["FN"],
        "full_det_J64_start0_FP": full_det["J64_start0"]["FP"],
        "full_det_J64_start0_TN": full_det["J64_start0"]["TN"],
        "full_det_J64_start0_TPR": round(full_det["J64_start0"]["TPR"], 5),
        "full_det_J64_start0_FPR": round(full_det["J64_start0"]["FPR"], 5),
        "full_det_J256_start0_TP": full_det["J256_start0"]["TP"],
        "full_det_J256_start0_FN": full_det["J256_start0"]["FN"],
        "full_det_J256_start0_FP": full_det["J256_start0"]["FP"],
        "full_det_J256_start0_TN": full_det["J256_start0"]["TN"],
        "full_det_J256_start0_TPR": round(full_det["J256_start0"]["TPR"], 5),
        "full_det_J256_start0_FPR": round(full_det["J256_start0"]["FPR"], 5),
        "full_det_J64_all_TP": full_det["J64_all"]["TP"],
        "full_det_J64_all_FN": full_det["J64_all"]["FN"],
        "full_det_J64_all_FP": full_det["J64_all"]["FP"],
        "full_det_J64_all_TN": full_det["J64_all"]["TN"],
        "full_det_J256_all_TP": full_det["J256_all"]["TP"],
        "full_det_J256_all_FN": full_det["J256_all"]["FN"],
        "full_det_J256_all_FP": full_det["J256_all"]["FP"],
        "full_det_J256_all_TN": full_det["J256_all"]["TN"],
        "strong_detected_start0_J64": full_det["J64_start0"]["strong_TP"],
        "strong_total_start0_J64": full_det["J64_start0"]["strong_total"],
        "strong_detected_start0_J256": full_det["J256_start0"]["strong_TP"],
        "strong_total_start0_J256": full_det["J256_start0"]["strong_total"],
    }

    full = {
        "integrity": {
            "curves_certified": 20, "rows": 6000, "tables": 1200, "starts_per_table": 5,
            "runs_per_table": 5, "steps_per_run": STEPS, "seed": 19562026,
        },
        "per_J": per_J,
        "scaling": {
            "pooled_strong_slope": slope_pooled_strong,
            "pooled_all_slope": slope_pooled_all,
            "start0_strong_slope": slope_start0_strong,
            "pooled_strong_ratios_64_128_256": ratios_strong,
            "pooled_all_ratios_64_128_256": ratios_all,
            "J_minus_2_factor_per_doubling": 4.0,
            "J_minus_3_factor_per_doubling": 8.0,
        },
        "per_J_verified": per_J,
        "full_detector": full_det,
    }
    (HERE / "analysis_results.json").write_text(json.dumps(full, indent=2), encoding="utf-8")

    print("T-1956 verifier: 20 curves certified, 6000 rows decoded (1200 tables x 5 starts, 4e6 additions each)")
    print("J   start0_deg  start0_rate  pooled_deg  pooled_rate  strong_pooled  strong_rate  always_trapped  flips")
    for x in per_J:
        print("%3d %10d %11.4f %11d %12.4f %13d %12.5f %15d %6d" % (
            x["J"], x["start0_degraded"], x["start0_rate"], x["pooled_degraded"], x["pooled_rate"],
            x["pooled_strong"], x["pooled_strong_rate"], x["always_trapped_tables"],
            x["start0_deg_flip_to_clean"]))
    print("pooled strong slope %.4f; pooled all slope %.4f; start0 strong slope %.4f" % (
        slope_pooled_strong, slope_pooled_all, slope_start0_strong))
    for nm in ["J64_start0", "J256_start0", "J64_all", "J256_all"]:
        x = full_det[nm]
        print("full_det %s TP=%d FN=%d FP=%d TN=%d TPR=%.4f FPR=%.4f strong=%d/%d" % (
            nm, x["TP"], x["FN"], x["FP"], x["TN"], x["TPR"], x["FPR"], x["strong_TP"], x["strong_total"]))
    print("ECDLP_RESULT_JSON: " + json.dumps(expected, separators=(",", ":"), sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
