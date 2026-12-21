#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2196 (activity-gated trap detector, scalar-class G6)."""
import base64
import hashlib
import json
import math
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (8, 16, 32, 64)
BASES = {8: 2240, 16: 2340, 32: 2440, 64: 2540}
STEPS = 16_000_000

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

def cls_of(J, lag2_16m):
    if lag2_16m == 0:
        return "clean"
    a_eff = STEPS / (J * lag2_16m)
    if a_eff < 0.5:
        return "deep"
    if a_eff < 5.0:
        return "mild"
    return "clean"

def cm_stats(rows, pred_fn):
    tp = fn = fp = tn = 0
    for rw in rows:
        is_d = (rw["cls"] == "deep")
        pr = pred_fn(rw)
        if is_d and pr:
            tp += 1
        elif is_d and not pr:
            fn += 1
        elif not is_d and pr:
            fp += 1
        else:
            tn += 1
    rec = tp / (tp + fn) if (tp + fn) > 0 else None
    prec = tp / (tp + fp) if (tp + fp) > 0 else None
    fpr = fp / (fp + tn) if (fp + tn) > 0 else None
    return {
        "tp": tp, "fn": fn, "fp": fp, "tn": tn,
        "rec": round(rec, 5) if rec is not None else None,
        "prec": round(prec, 5) if prec is not None else None,
        "fpr": round(fpr, 5) if fpr is not None else None,
    }

def main():
    t0 = time.monotonic()
    raw = zlib.decompress(base64.b64decode(open("t2196_pack.b64").read().strip()))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2196P1\0"
    pos = 8
    curves = []
    for ci in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1
        curves.append((p, b, r, lam))

    rows = []
    seen = set()
    for _ in range(1200):
        ci, J, table, sidx, l8, l16, e8, e16, dp, ds = struct.unpack_from("<BBHIIIIIBI", raw, pos)
        pos += 29
        assert 0 <= ci < 20 and J in JS and sidx in (0, 1, 2)
        assert BASES[J] <= table < BASES[J] + 100
        assert (table - BASES[J]) // 5 == ci
        assert l8 <= l16 and e8 <= e16 and 0 <= dp <= 64
        key = (ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        rows.append({
            "ci": ci, "J": J, "table": table, "s": sidx,
            "l8": l8, "l16": l16, "e8": e8, "e16": e16,
            "dp": dp, "ds": ds, "cls": cls_of(J, l16),
        })
    assert pos == len(raw) and len(rows) == 1200

    # Per-J classes, ungated detP>=6 vs gated (detP>=6 and l16 > l8)
    by_j = {}
    per_js = {}
    for J in JS:
        jr = [x for x in rows if x["J"] == J]
        cc = {k: sum(1 for x in jr if x["cls"] == k) for k in ("deep", "mild", "clean")}
        ug = cm_stats(jr, lambda x: x["dp"] >= 6)
        gt = cm_stats(jr, lambda x: x["dp"] >= 6 and x["l16"] > x["l8"])
        by_j[str(J)] = {"cls": cc, "ug6": ug, "gt6": gt}
        for sidx in (0, 1, 2):
            sr = [x for x in jr if x["s"] == sidx]
            scc = [sum(1 for x in sr if x["cls"] == k) for k in ("deep", "mild", "clean")]
            sgt = cm_stats(sr, lambda x: x["dp"] >= 6 and x["l16"] > x["l8"])
            sug = cm_stats(sr, lambda x: x["dp"] >= 6)
            per_js[f"{J}_{sidx}"] = {"c": scc, "ug": [sug["tp"], sug["fn"], sug["fp"], sug["tn"]], "gt": [sgt["tp"], sgt["fn"], sgt["fp"], sgt["tn"]]}

    ug_all = cm_stats(rows, lambda x: x["dp"] >= 6)
    gt_all = cm_stats(rows, lambda x: x["dp"] >= 6 and x["l16"] > x["l8"])
    jge16 = [x for x in rows if x["J"] >= 16]
    ug_ge16 = cm_stats(jge16, lambda x: x["dp"] >= 6)
    gt_ge16 = cm_stats(jge16, lambda x: x["dp"] >= 6 and x["l16"] > x["l8"])

    # Breakdown of ungated and gated false positives (dead l8==l16 vs active l16>l8)
    ug_fps = [x for x in rows if x["cls"] != "deep" and x["dp"] >= 6]
    gt_fps = [x for x in ug_fps if x["l16"] > x["l8"]]
    dead_fps = [x for x in ug_fps if x["l16"] == x["l8"]]
    dead_surv = sum(1 for x in gt_fps if x["l16"] == x["l8"])
    gt_fp_cls = {k: sum(1 for x in gt_fps if x["cls"] == k) for k in ("mild", "clean")}
    gt_fp_by_j = {str(J): sum(1 for x in gt_fps if x["J"] == J) for J in JS}
    dead_p_hist = {}
    act_p_hist = {}
    for x in dead_fps:
        dead_p_hist[str(x["dp"])] = dead_p_hist.get(str(x["dp"]), 0) + 1
    for x in gt_fps:
        act_p_hist[str(x["dp"])] = act_p_hist.get(str(x["dp"]), 0) + 1

    # Deep rows with l16 == l8
    deep_dead = sum(1 for x in rows if x["cls"] == "deep" and x["l16"] <= x["l8"])

    # Secondary: detP >= 5/6/7 x gate
    sec_thr = {}
    for thr in (5, 6, 7):
        u = cm_stats(rows, lambda x, t=thr: x["dp"] >= t)
        g = cm_stats(rows, lambda x, t=thr: x["dp"] >= t and x["l16"] > x["l8"])
        sec_thr[str(thr)] = {"ug": [u["tp"], u["fn"], u["fp"], u["tn"], u["rec"], u["prec"]], "gt": [g["tp"], g["fn"], g["fp"], g["tn"], g["rec"], g["prec"]]}

    # Pre-stated verdict logic
    p_ge16 = gt_ge16["prec"] if gt_ge16["prec"] is not None else 0.0
    p_all = gt_all["prec"] if gt_all["prec"] is not None else 0.0
    p_j8 = by_j["8"]["gt6"]["prec"] if by_j["8"]["gt6"]["prec"] is not None else 0.0
    all_deep_rec_100 = (gt_all["fn"] == 0 and deep_dead == 0)
    if all_deep_rec_100 and p_ge16 >= 0.95 and p_all >= 0.85 and p_j8 >= 0.38 and dead_surv == 0 and gt_fp_cls["clean"] == 0:
        verdict = "supports"
    elif (deep_dead > 0) or (p_ge16 < 0.90) or (p_j8 < 0.34) or (dead_surv > 0):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2196",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha[:16],
        "curves_cert": 20,
        "runs": 1200,
        "deep_dead": deep_dead,
        "dead_surv": dead_surv,
        "gt_fp_cls": gt_fp_cls,
        "gt_fp_by_j": gt_fp_by_j,
        "dead_fp_n": len(dead_fps),
        "dead_p_hist": dead_p_hist,
        "act_p_hist": act_p_hist,
        "ug_all": ug_all,
        "gt_all": gt_all,
        "ug_ge16": ug_ge16,
        "gt_ge16": gt_ge16,
        "by_j": by_j,
        "per_js": per_js,
        "sec_thr": sec_thr,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print(js)

if __name__ == "__main__":
    main()
