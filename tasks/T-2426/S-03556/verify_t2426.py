#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2426 (interpolated-J deep-trap census, scalar-class G6)."""
import base64
import hashlib
import json
import math
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (36, 44, 52, 60, 72, 88, 112, 160)
BASES = {36: 2240, 44: 2340, 52: 2440, 60: 2540, 72: 2640, 88: 2740, 112: 2840, 160: 2940}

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

def wilson95(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    mid = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / den
    return [round(max(0.0, mid - half), 5), round(min(1.0, mid + half), 5)]

def cls_of(prod):
    if prod > 32_000_000:
        return "deep"
    if prod <= 3_200_000:
        return "clean"
    return "mild"

def solve_linear(A, b):
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r == col:
                continue
            f = M[r][col]
            for j in range(col, n + 1):
                M[r][j] -= f * M[col][j]
    return [M[i][n] for i in range(n)]

def ols_design(X, y):
    n = len(y)
    k = len(X[0])
    XtX = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(k)] for a in range(k)]
    Xty = [sum(X[i][a] * y[i] for i in range(n)) for a in range(k)]
    beta = solve_linear(XtX, Xty)
    sse = sum((y[i] - sum(X[i][a] * beta[a] for a in range(k))) ** 2 for i in range(n))
    aic = n * math.log(max(sse / n, 1e-18)) + 2 * k
    return beta, sse, aic

def main():
    t0 = time.monotonic()
    raw = zlib.decompress(base64.b64decode(open("t2426_pack.b64").read().strip()))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2426P1\0"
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
    dfs = []
    salt_ratios = {}
    fit_x = []
    fit_y = []
    for J in JS:
        jr = [x for x in rows if x[1] == J]
        cc = [sum(1 for x in jr if x[5] == k) for k in ("clean", "mild", "deep")]
        df = cc[2] / len(jr)
        dfs.append(df)
        ds = [x[6] for x in jr if x[5] == "deep"]
        nds = [x[6] for x in jr if x[5] != "deep"]
        gap = sum(1 for x in jr if 10_000_000 <= x[6] <= 50_000_000)
        s_info = []
        s_dcounts = []
        for sidx in (0, 1, 2):
            sr = [x for x in jr if x[3] == sidx]
            sc = [sum(1 for x in sr if x[5] == k) for k in ("clean", "mild", "deep")]
            sd = [x[6] for x in sr if x[5] == "deep"]
            s_dcounts.append(sc[2])
            s_info.append([sc[0], sc[1], sc[2], round(sc[2] / 100.0, 3), wilson95(sc[2], 100)])
        if min(s_dcounts) > 0:
            sr_val = max(s_dcounts) / min(s_dcounts)
        elif max(s_dcounts) > 0:
            sr_val = 999.0
        else:
            sr_val = 1.0
        salt_ratios[str(J)] = [round(sr_val, 4), max(s_dcounts), min(s_dcounts)]
        if ds:
            fit_x.append(math.log(J))
            fit_y.append(math.log(min(ds)))
        by_j[str(J)] = {
            "c": cc,
            "df": round(df, 4),
            "ci": wilson95(cc[2], len(jr)),
            "dmin": round(min(ds) / 1e6, 2) if ds else None,
            "ndmax": round(max(nds) / 1e6, 2),
            "gap": gap,
            "s": s_info,
        }

    # Criterion (a): non-monotonic bump at J in {52, 60, 72} OR salt deep-count ratio >= 1.5 at J60/J72 (max >= 8)
    bump_hit = False
    for idx in (2, 3, 4):  # JS[2]=52, JS[3]=60, JS[4]=72
        l, m, r_ = dfs[idx - 1], dfs[idx], dfs[idx + 1]
        if (m - l >= 0.02 and m - r_ >= 0.02) or (l > 0 and r_ > 0 and m / l >= 1.35 and m / r_ >= 1.35):
            bump_hit = True
    salt_hit = any(
        salt_ratios[str(J)][0] >= 1.5 and salt_ratios[str(J)][1] >= 8
        for J in (60, 72)
    )
    crit_a = bump_hit or salt_hit

    # Criterion (b): log(deep_min) ~ log(J) single power (k=2) vs broken-knot at J=60 (k=3)
    lk = math.log(60.0)
    X1 = [[1.0, lx] for lx in fit_x]
    X3 = [[1.0, lx, max(0.0, lx - lk)] for lx in fit_x]
    b1, sse1, aic1 = ols_design(X1, fit_y)
    b3, sse3, aic3 = ols_design(X3, fit_y)
    delta_aic = aic1 - aic3
    crit_b = delta_aic >= 4.0

    # Also discontinuous 4-param split at J <= 60 vs > 60 (secondary)
    X4 = [[1.0, lx, 1.0 if lx > lk else 0.0, (lx - lk) if lx > lk else 0.0] for lx in fit_x]
    b4, sse4, aic4 = ols_design(X4, fit_y)

    # Refutes check
    non_inc = all(dfs[i + 1] <= dfs[i] + 0.01 for i in range(len(dfs) - 1))
    all_sr_lt_135 = all(salt_ratios[str(J)][0] < 1.35 for J in JS)
    aic_single_ok = (aic1 <= aic3 + 2.0)

    if crit_a and crit_b:
        verdict = "supports"
    elif non_inc and all_sr_lt_135 and aic_single_ok:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    # First J with deep fraction <= 2%
    first_le2 = next((J for J, df in zip(JS, dfs) if df <= 0.02), None)
    if first_le2 is None:
        first_bin = "not_reached_by_J160"
    elif first_le2 in (88, 112):
        first_bin = "in_88_112"
    elif first_le2 < 88:
        first_bin = "below_88"
    else:
        first_bin = "above_112"

    # Detector summary (secondary)
    tp = sum(1 for x in rows if x[5] == "deep" and x[4] >= 6)
    fn = sum(1 for x in rows if x[5] == "deep" and x[4] < 6)
    fp = sum(1 for x in rows if x[5] != "deep" and x[4] >= 6)
    tn = sum(1 for x in rows if x[5] != "deep" and x[4] < 6)

    out = {
        "task": "T-2426",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha[:16],
        "runs": 2400,
        "gap_total": sum(1 for x in rows if 10_000_000 <= x[6] <= 50_000_000),
        "first_le2": first_le2,
        "first_bin": first_bin,
        "det6": [tp, fn, fp, tn],
        "by_j": by_j,
        "salt_ratios": salt_ratios,
        "single": {"b": [round(v, 4) for v in b1], "sse": round(sse1, 4), "aic": round(aic1, 3)},
        "knot60": {"b": [round(v, 4) for v in b3], "sse": round(sse3, 4), "aic": round(aic3, 3), "daic": round(delta_aic, 3)},
        "split60": {"sse": round(sse4, 4), "aic": round(aic4, 3)},
        "flags": {"bump": bump_hit, "salt": salt_hit, "a": crit_a, "b": crit_b, "non_inc": non_inc, "sr_lt135": all_sr_lt_135, "aic_ok": aic_single_ok},
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print(js)

if __name__ == "__main__":
    main()
