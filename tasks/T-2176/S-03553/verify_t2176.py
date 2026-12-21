#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2176 (mid-J deep-trap transition, scalar-class G6)."""
import base64
import hashlib
import json
import math
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (40, 48, 56, 64, 80, 96, 128, 192)
BASES = {40: 1440, 48: 1540, 56: 1640, 64: 1740, 80: 1840, 96: 1940, 128: 2040, 192: 2140}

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

def cls_of(prod):
    if prod > 32_000_000:
        return "deep"
    if prod <= 3_200_000:
        return "clean"
    return "mild"

def cm(rows, pred_fn):
    tp = fn = fp = tn = 0
    for r in rows:
        is_d = (r[5] == "deep")
        pr = pred_fn(r[4])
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
    return [tp, fn, fp, tn, round(rec, 5) if rec is not None else None, round(prec, 5) if prec is not None else None]

def ols(pts):
    if len(pts) < 2:
        return [None, None, None]
    xs = [a for a, _ in pts]
    ys = [b for _, b in pts]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    sxx = sum((a - mx) ** 2 for a in xs)
    if sxx == 0:
        return [0.0, round(my, 4), round(sum((b - my) ** 2 for b in ys), 4)]
    sl = sum((a - mx) * (b - my) for a, b in pts) / sxx
    ic = my - sl * mx
    sse = sum((b - (ic + sl * a)) ** 2 for a, b in pts)
    return [round(sl, 4), round(ic, 4), round(sse, 4)]

def main():
    t0 = time.monotonic()
    raw = zlib.decompress(base64.b64decode(open("t2176_pack.b64").read().strip()))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2176P1\0"
    pos = 8
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1

    rows = []
    seen = set()
    for _ in range(2400):
        ci, J, table, sidx, l16, dp = struct.unpack_from("<BBHBIB", raw, pos)
        pos += 10
        assert 0 <= ci < 20 and J in JS and sidx in (0, 1, 2)
        assert BASES[J] <= table < BASES[J] + 100 and (table - BASES[J]) // 5 == ci
        assert 0 <= dp <= 64
        key = (ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        prod = J * l16
        rows.append((ci, J, table, sidx, dp, cls_of(prod), prod))
    assert pos == len(raw) and len(rows) == 2400

    by_j = {}
    spread = {}
    rep_res = []
    fit_pts = []
    for J in JS:
        jr = [x for x in rows if x[1] == J]
        cc = [sum(1 for x in jr if x[5] == k) for k in ("clean", "mild", "deep")]
        ds = [x[6] for x in jr if x[5] == "deep"]
        nds = [x[6] for x in jr if x[5] != "deep"]
        gap = sum(1 for x in jr if 10_000_000 <= x[6] <= 50_000_000)
        salt_dmins = []
        salt_info = []
        for sidx in (0, 1, 2):
            sr = [x for x in jr if x[3] == sidx]
            sd = [x[6] for x in sr if x[5] == "deep"]
            sc = [sum(1 for x in sr if x[5] == k) for k in ("clean", "mild", "deep")]
            salt_info.append([sc[0], sc[1], sc[2], round(min(sd) / 1e6, 2) if sd else None])
            if sd:
                salt_dmins.append(min(sd))
        if salt_dmins:
            lvs = [math.log(v) for v in salt_dmins]
            mlv = sum(lvs) / len(lvs)
            rep_res.extend([(v - mlv) ** 2 for v in lvs])
            sp_val = max(salt_dmins) / min(salt_dmins) if len(salt_dmins) >= 2 else None
        else:
            sp_val = None
        if ds:
            fit_pts.append((math.log(J), math.log(min(ds))))
        spread[str(J)] = round(sp_val, 4) if sp_val is not None else None
        by_j[str(J)] = {
            "c": cc,
            "df": round(cc[2] / len(jr), 4),
            "dmin": round(min(ds) / 1e6, 2) if ds else None,
            "dmax": round(max(ds) / 1e6, 2) if ds else None,
            "ndmax": round(max(nds) / 1e6, 2),
            "gap": gap,
            "s": salt_info,
        }

    # Confusion matrices and histograms
    gap_total = sum(1 for x in rows if 10_000_000 <= x[6] <= 50_000_000)
    det_cm = {
        "gt0": cm(rows, lambda d: d > 0),
        "ge5": cm(rows, lambda d: d >= 5),
        "ge6": cm(rows, lambda d: d >= 6),
        "ge7": cm(rows, lambda d: d >= 7),
    }
    deep_p = {}
    fp6_p = {}
    for x in rows:
        if x[5] == "deep":
            deep_p[str(x[4])] = deep_p.get(str(x[4]), 0) + 1
        elif x[4] >= 6:
            fp6_p[str(x[4])] = fp6_p.get(str(x[4]), 0) + 1

    # Single-power vs broken log(deep_min) ~ log(J) fits
    single_fit = ols(fit_pts)
    best_split = None
    for k in range(2, len(fit_pts) - 1):
        fl = ols(fit_pts[:k])
        fr = ols(fit_pts[k:])
        sse = (fl[2] or 0.0) + (fr[2] or 0.0)
        if best_split is None or sse < best_split[2]:
            best_split = [k, round(math.exp(fit_pts[k - 1][0])), round(sse, 4), fl[0], fr[0]]
    rep_var = sum(rep_res) / max(1, len(rep_res) - len(fit_pts)) if len(rep_res) > len(fit_pts) else 0.0
    across_var = (single_fit[2] / max(1, len(fit_pts) - 2)) if (single_fit[2] is not None and len(fit_pts) > 2) else 0.0

    # Pre-registered (A)-(C) criteria
    dfs_40_56 = [by_j[str(J)]["df"] for J in (40, 48, 56)]
    dmins_40_56 = [by_j[str(J)]["dmin"] for J in (40, 48, 56)]
    dfs_ge96 = [by_j[str(J)]["df"] for J in (96, 128, 192)]
    A_sup = (
        all(x >= 0.10 for x in dfs_40_56)
        and all(x <= 0.02 for x in dfs_ge96)
        and all(x is not None and 40.0 <= x <= 200.0 for x in dmins_40_56)
    )
    sp64 = spread["64"]
    sp128 = spread["128"]
    B_sup = (sp64 is not None and sp64 >= 1.5) or (sp128 is not None and sp128 >= 1.5)
    C_sup = (det_cm["ge6"][1] == 0) and ((det_cm["ge6"][5] or 0.0) >= 0.80) and (gap_total == 0)

    mean_40_56 = sum(dfs_40_56) / 3.0
    A_ref = (mean_40_56 < 0.05) or (mean_40_56 > 0.30) or any(by_j[str(J)]["df"] > 0.08 for J in (128, 192))
    B_ref = ((sp64 is not None and sp64 < 1.2) and (sp128 is not None and sp128 < 1.2))
    C_ref = (det_cm["ge6"][1] > 0) or ((det_cm["ge6"][5] or 0.0) < 0.60) or (gap_total > 0)

    if A_sup and B_sup and C_sup:
        verdict = "supports"
    elif A_ref or B_ref or C_ref:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2176",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha[:16],
        "runs": 2400,
        "gap_10m_50m": gap_total,
        "by_j": by_j,
        "spread": spread,
        "det_cm": det_cm,
        "deep_p": deep_p,
        "fp6_p": fp6_p,
        "single_fit": single_fit,
        "best_split": best_split,
        "rep_var": round(rep_var, 4),
        "across_var": round(across_var, 4),
        "flags": {"A_sup": A_sup, "B_sup": B_sup, "C_sup": C_sup, "A_ref": A_ref, "B_ref": B_ref, "C_ref": C_ref},
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print(js)

if __name__ == "__main__":
    main()
