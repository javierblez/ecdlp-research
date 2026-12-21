#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for T-3038 (adaptive threshold & P=7 vs P=6_(1,2) scaling)."""
import base64
import collections
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (8, 12, 16, 20, 24, 32)


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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


def wilson95(k, n):
    if n == 0:
        return [0.0, 1.0]
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    mid = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / den
    return [round(max(0.0, mid - half), 4), round(min(1.0, mid + half), 4)]


def fit_logistic(pts):
    # pts = list of (J, y in {0, 1})
    b0, b1 = 0.0, -0.05
    for _ in range(25):
        g0 = g1 = h00 = h01 = h11 = 0.0
        for x, y in pts:
            z = max(-30.0, min(30.0, b0 + b1 * x))
            p = 1.0 / (1.0 + math.exp(-z))
            w = p * (1.0 - p)
            g0 += y - p
            g1 += (y - p) * x
            h00 += w
            h01 += w * x
            h11 += w * x * x
        det = h00 * h11 - h01 * h01
        if det <= 1e-12:
            break
        d0 = (h11 * g0 - h01 * g1) / det
        d1 = (-h01 * g0 + h00 * g1) / det
        b0 += d0
        b1 += d1
        if abs(d0) + abs(d1) < 1e-8:
            break
    return b0, b1


def main():
    t0 = time.perf_counter()
    b64 = open("t3038_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1
    rows = []
    seen = set()
    for _ in range(2400):
        ci, J, table, sidx, l8, l16, e8, e16, dp = struct.unpack_from("<BBHBIIIIB", raw, pos)
        pos += 22
        assert 0 <= ci < 20 and J in JS and 0 <= sidx < 4
        ji = JS.index(J)
        assert 13000 + 100 * ji <= table < 13000 + 100 * (ji + 1)
        assert (table - (13000 + 100 * ji)) // 5 == ci
        assert 0 <= dp <= 128
        key = (ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        rows.append((ci, J, table, sidx, l8, l16, e8, e16, dp))
    assert pos == len(raw) and len(rows) == 2400

    cm_adap = [0, 0, 0, 0]
    cm_500 = [0, 0, 0, 0]
    unlabelled_hi = 0
    by_j = {}
    logreg_pts = []
    logreg_by_curve = collections.defaultdict(list)

    for ci, J, tbl, sidx, l8, l16, e8, e16, dp in rows:
        dl = l16 - l8
        pred = (dp >= 6 and l16 > l8)
        t_adap = (dl >= 0.9 * (8_000_000.0 / dp)) if dp > 0 else (dl >= 500_000)
        if dp == 0 and dl >= 100_000:
            unlabelled_hi += 1
        t_500 = (dl >= 500_000)
        ia = 0 if (pred and t_adap) else 1 if pred else 2 if t_adap else 3
        i5 = 0 if (pred and t_500) else 1 if pred else 2 if t_500 else 3
        cm_adap[ia] += 1
        cm_500[i5] += 1

    for J in JS:
        cnt = collections.Counter()
        for ci, j, tbl, sidx, l8, l16, e8, e16, dp in rows:
            if j != J or dp < 6:
                continue
            dl, de = l16 - l8, e16 - e8
            if dl < 0.9 * (8_000_000.0 / dp):
                continue
            q = (round(dp * dl / 8_000_000.0), round(dp * de / 8_000_000.0))
            if dp == 6 and q == (1, 2):
                cnt["p6_12"] += 1
                logreg_pts.append((J, 1))
                logreg_by_curve[ci].append((J, 1))
            elif dp == 6 and q == (2, 2):
                cnt["p6_22"] += 1
                logreg_pts.append((J, 0))
                logreg_by_curve[ci].append((J, 0))
            elif dp == 7 and q == (2, 2):
                cnt["p7_22"] += 1
            elif dp == 8 and q == (2, 2):
                cnt["p8_22"] += 1
            elif dp == 8 and q == (3, 3):
                cnt["p8_33"] += 1
            else:
                cnt["other"] += 1
        n22 = max(1, cnt["p6_22"])
        by_j[str(J)] = {
            "p6_12": cnt["p6_12"],
            "p6_22": cnt["p6_22"],
            "p7_22": cnt["p7_22"],
            "p8_22": cnt["p8_22"],
            "p8_33": cnt["p8_33"],
            "oth": cnt["other"],
            "r_612": round(cnt["p6_12"] / n22, 3),
            "r_722": round(cnt["p7_22"] / n22, 3),
            "r_822": round(cnt["p8_22"] / n22, 3),
        }

    b0, b1 = fit_logistic(logreg_pts)
    rng = random.Random(3038)
    bs = []
    for _ in range(1000):
        sample = []
        for _ in range(20):
            sample.extend(logreg_by_curve[rng.randrange(20)])
        if any(y == 1 for _, y in sample) and any(y == 0 for _, y in sample):
            bs.append(fit_logistic(sample)[1])
    bs.sort()
    ci_lo = bs[int(0.025 * len(bs))]
    ci_hi = bs[int(0.975 * len(bs))]

    prec_a = cm_adap[0] / max(1, cm_adap[0] + cm_adap[1])
    rec_a = cm_adap[0] / max(1, cm_adap[0] + cm_adap[2])
    prec_5 = cm_500[0] / max(1, cm_500[0] + cm_500[1])
    rec_5 = cm_500[0] / max(1, cm_500[0] + cm_500[2])

    supports = (prec_a >= 0.995 and rec_a >= 0.990 and b1 < -0.04 and ci_hi < 0.0)
    refutes = (prec_a < 0.95 or (ci_lo <= 0.0 <= ci_hi))
    verdict = "supports" if supports else ("refutes" if refutes else "inconclusive")

    out = {
        "ok": True,
        "task": "T-3038",
        "runs": len(rows),
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "adap": {"cm": cm_adap, "prec": round(prec_a, 4), "prec_ci": wilson95(cm_adap[0], cm_adap[0] + cm_adap[1]), "rec": round(rec_a, 4)},
        "fixed500": {"cm": cm_500, "prec": round(prec_5, 4), "rec": round(rec_5, 4)},
        "unlabelled_dl16_ge_100k": unlabelled_hi,
        "p6_12_vs_22_logreg": {"n": len(logreg_pts), "b0": round(b0, 4), "slope_per_j": round(b1, 5), "ci95": [round(ci_lo, 5), round(ci_hi, 5)]},
        "by_j": by_j,
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
