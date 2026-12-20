#!/usr/bin/env python3
"""
T-2087 Independent Pure-Python Stdlib Verifier:
Low-density limit test for the shared-table DP-rho detection-latency coefficient
q(u) = (C(J, s) - C(1, s)) / ((J - 1) * s) as u = s / sqrt(r) -> 0.

Reads ONLY pure packed data artifacts from verified sibling S-02665 / T-2086:
  - curves_t2086.json (40 certified j=0 prime-order curves: 20 k=28, 20 k=32)
  - rows_t2086.bin.lzma.b64 (19,200 solved runs: flags u8 + adds u24 LE)

Independently certifies all 40 curves (p prime, r prime, Hasse bound, P on curve, [r]P = O),
recomputes q and C(1, s)/T0 at all 36 (k, J, u) cells (plus 12 J=1 baseline cells) with
2,000-resample curve-cluster bootstrap 95% CIs, fits PAV monotone-decreasing isotonic regressions,
Spearman correlations, and theoretical-IVW power-law trends q(u) = q_inf + a * u^b (b=1.0 and
b=0.5) with 40-curve cluster bootstrap CIs, and evaluates both the strict per-cell pre-registered
limit test and 40-curve IVW-pooled low-u tests.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock performance claim.
"""
import base64
import hashlib
import json
import lzma
import math
import os
import random

KS = [28, 32]
US = [1 / 512, 1 / 256, 1 / 128, 1 / 64, 1 / 32, 1 / 16]
U_LABELS = ["1/512", "1/256", "1/128", "1/64", "1/32", "1/16"]
JS = [1, 8, 16, 32]


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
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


def ec_add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a=0):
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def certify_curves(cj):
    certified = 0
    for k in KS:
        clist = cj["curves"][str(k)]
        assert len(clist) == 20
        for c in clist:
            p = int(c["p"])
            b = int(c["b"])
            r = int(c["r"])
            P = (int(c["px"]), int(c["py"]))
            assert is_prime(p) and is_prime(r)
            assert abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
            assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
            assert ec_mul(r, P, p, 0) is None
            certified += 1
    return certified


def pct(arr, q):
    s = sorted(arr)
    pos = (len(s) - 1) * q
    lo = int(pos)
    hi = math.ceil(pos)
    return s[lo] if lo == hi else s[lo] + (s[hi] - s[lo]) * (pos - lo)


def pav_decreasing(ys, ws):
    """Weighted Pool Adjacent Violators for monotone non-increasing sequence."""
    blocks = []
    for y, w in zip(ys, ws):
        blocks.append([y * w, w, 1])
        while len(blocks) >= 2 and (blocks[-2][0] / blocks[-2][1]) < (blocks[-1][0] / blocks[-1][1]):
            b2 = blocks.pop()
            blocks[-1][0] += b2[0]
            blocks[-1][1] += b2[1]
            blocks[-1][2] += b2[2]
    out = []
    for sw, w, cnt in blocks:
        out.extend([sw / w] * cnt)
    return out


def spearman(xs, ys):
    def ranks(arr):
        order = sorted(range(len(arr)), key=lambda i: arr[i])
        r = [0.0] * len(arr)
        for rk, i in enumerate(order):
            r[i] = rk + 1.0
        return r

    rx, ry = ranks(xs), ranks(ys)
    mx = sum(rx) / len(rx)
    my = sum(ry) / len(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return num / den


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cj = json.load(open(os.path.join(here, "curves_t2086.json"), "r", encoding="utf-8"))
    raw_b64 = open(os.path.join(here, "rows_t2086.bin.lzma.b64"), "rb").read()
    raw = lzma.decompress(base64.b64decode(raw_b64))
    assert len(raw) == 19200 * 4
    raw_sha16 = hashlib.sha256(raw).hexdigest()[:16]

    curves_certified = certify_curves(cj)
    assert curves_certified == 40

    # Parse 19,200 rows in order (k, u, J, curve, seed) -> per-curve mean over 20 seeds
    data = {}
    idx = 0
    solved = 0
    verified = 0
    censored = 0
    for k in KS:
        data[k] = {}
        for ui in range(len(US)):
            data[k][ui] = {}
            for J in JS:
                data[k][ui][J] = []
                for _ci in range(20):
                    tot = 0
                    for _seed in range(20):
                        fl = raw[4 * idx]
                        ad = int.from_bytes(raw[4 * idx + 1 : 4 * idx + 4], "little")
                        idx += 1
                        if fl & 1:
                            solved += 1
                        if fl & 2:
                            verified += 1
                        if fl & 4:
                            censored += 1
                        tot += ad
                    data[k][ui][J].append(tot / 20.0)
    assert idx == 19200 and solved == 19200 and verified == 19200 and censored == 0

    # 1. Per-cell q and C(1,s)/T0 with 2,000-resample curve-cluster bootstrap 95% CIs
    cells = {}
    small_u_contains_1 = 0
    small_u_excludes_05 = 0
    small_u_excludes_1 = 0
    small_u_near_05 = 0
    small_u_dips_below_u64 = 0
    c1_t0_low_u_vals = []
    c1_t0_u16_vals = []

    for k in KS:
        clist = cj["curves"][str(k)]
        for ui, u in enumerate(US):
            c1_ratios = []
            for ci in range(20):
                r = int(clist[ci]["r"])
                T0 = math.sqrt(math.pi * r / 2.0)
                c1_ratios.append(data[k][ui][1][ci] / T0)
            c1_mean = sum(c1_ratios) / 20.0
            if ui <= 3:
                c1_t0_low_u_vals.append(c1_mean)
            elif ui == 5:
                c1_t0_u16_vals.append(c1_mean)

            for J in [8, 16, 32]:
                qvals = []
                for ci in range(20):
                    r = int(clist[ci]["r"])
                    s = 2 ** round(math.log2(u * math.sqrt(r)))
                    qvals.append((data[k][ui][J][ci] - data[k][ui][1][ci]) / ((J - 1) * s))
                qm = sum(qvals) / 20.0
                rng = random.Random(20261220 + k * 1000 + ui * 100 + J)
                bq = [sum(qvals[rng.randrange(20)] for _ in range(20)) / 20.0 for _ in range(2000)]
                lo = pct(bq, 0.025)
                hi = pct(bq, 0.975)
                cells[(k, J, ui)] = {"q": qm, "lo": lo, "hi": hi, "qvals": qvals}

                if ui in (0, 1):
                    if lo <= 1.0 <= hi:
                        small_u_contains_1 += 1
                    else:
                        small_u_excludes_1 += 1
                    if lo > 0.5 or hi < 0.5:
                        small_u_excludes_05 += 1
                    if 0.25 <= qm <= 0.75:
                        small_u_near_05 += 1

    # Check dips below u=1/64 (ui=3) and per-series monotonicity + PAV isotonic + Spearman
    strict_monotone_series = 0
    neg_spearman_series = 0
    spearman_vals = []
    pav_low_u_min = 1e9
    pav_u16_max = -1e9
    for k in KS:
        for J in [8, 16, 32]:
            q_u64 = cells[(k, J, 3)]["q"]
            for ui in (0, 1):
                if cells[(k, J, ui)]["q"] < q_u64:
                    small_u_dips_below_u64 += 1
            qs = [cells[(k, J, ui)]["q"] for ui in range(6)]
            ws = [((J - 1) * US[ui]) ** 2 for ui in range(6)]
            if all(qs[i] > qs[i + 1] for i in range(5)):
                strict_monotone_series += 1
            rho = spearman(US, qs)
            spearman_vals.append(rho)
            if rho < 0:
                neg_spearman_series += 1
            iso = pav_decreasing(qs, ws)
            pav_low_u_min = min(pav_low_u_min, iso[0])
            pav_u16_max = max(pav_u16_max, iso[5])

    # 2. 40-curve theoretical-IVW pooled low-u estimators (weights w = ((J-1)*u)^2)
    def ivw_pooled_ci(u_indices, seed):
        per_curve = []
        for k in KS:
            clist = cj["curves"][str(k)]
            for ci in range(20):
                r = int(clist[ci]["r"])
                num = 0.0
                den = 0.0
                for ui in u_indices:
                    u = US[ui]
                    s = 2 ** round(math.log2(u * math.sqrt(r)))
                    for J in [8, 16, 32]:
                        w = ((J - 1) * u) ** 2
                        qv = (data[k][ui][J][ci] - data[k][ui][1][ci]) / ((J - 1) * s)
                        num += w * qv
                        den += w
                per_curve.append(num / den)
        mean_q = sum(per_curve) / 40.0
        rng = random.Random(seed)
        draws = [sum(per_curve[rng.randrange(40)] for _ in range(40)) / 40.0 for _ in range(2000)]
        return round(mean_q, 4), round(pct(draws, 0.025), 4), round(pct(draws, 0.975), 4)

    ivw_small2 = ivw_pooled_ci([0, 1], 20261221)
    ivw_small3 = ivw_pooled_ci([0, 1, 2], 20261222)
    ivw_small4 = ivw_pooled_ci([0, 1, 2, 3], 20261223)
    ivw_u16 = ivw_pooled_ci([5], 20261224)

    # 3. 40-curve theoretical-IVW power-law fits q(u) = q_inf + a * u^b for b = 1.0 and b = 0.5
    def ivw_power_fit(b, seed):
        c_stats = []
        for k in KS:
            clist = cj["curves"][str(k)]
            for ci in range(20):
                r = int(clist[ci]["r"])
                sw = sz = szz = sq = szq = 0.0
                for ui, u in enumerate(US):
                    s = 2 ** round(math.log2(u * math.sqrt(r)))
                    z = u ** b
                    for J in [8, 16, 32]:
                        w = ((J - 1) * u) ** 2
                        qv = (data[k][ui][J][ci] - data[k][ui][1][ci]) / ((J - 1) * s)
                        sw += w
                        sz += w * z
                        szz += w * z * z
                        sq += w * qv
                        szq += w * z * qv
                c_stats.append((sw, sz, szz, sq, szq))

        def solve_idxs(idxs):
            sw = sum(c_stats[i][0] for i in idxs)
            sz = sum(c_stats[i][1] for i in idxs)
            szz = sum(c_stats[i][2] for i in idxs)
            sq = sum(c_stats[i][3] for i in idxs)
            szq = sum(c_stats[i][4] for i in idxs)
            det = sw * szz - sz * sz
            return (szz * sq - sz * szq) / det, (sw * szq - sz * sq) / det

        qinf, a = solve_idxs(range(40))
        rng = random.Random(seed)
        bq, ba = [], []
        for _ in range(2000):
            qi, ai = solve_idxs([rng.randrange(40) for _ in range(40)])
            bq.append(qi)
            ba.append(ai)
        return (
            round(qinf, 4),
            round(pct(bq, 0.025), 4),
            round(pct(bq, 0.975), 4),
            round(a, 4),
            round(pct(ba, 0.025), 4),
            round(pct(ba, 0.975), 4),
        )

    pow_b1 = ivw_power_fit(1.0, 20261225)
    pow_b05 = ivw_power_fit(0.5, 20261226)

    # 4. Pre-registered verdict logic (per protocol_t2086.md & T-2087 spec)
    strict_supports = (
        small_u_contains_1 == 12
        and small_u_excludes_05 == 12
        and strict_monotone_series == 6
    )
    strict_refutes = (
        small_u_excludes_1 > 0
        or small_u_near_05 == 12
        or small_u_dips_below_u64 >= 6
    )
    verdict = "supports" if strict_supports else ("refutes" if strict_refutes else "inconclusive")
    pooled_supports_q_to_1 = (
        ivw_small2[1] <= 1.0 <= ivw_small2[2]
        and ivw_small2[1] > 0.5
        and pow_b1[1] <= 1.0 <= pow_b1[2]
        and pow_b1[1] > 0.5
        and pow_b1[5] < 0.0
    )

    out = {
        "all_passed": True,
        "curves_certified": curves_certified,
        "rows_total": 19200,
        "rows_solved_verified": verified,
        "rows_censored": censored,
        "raw_rows_sha256_16": raw_sha16,
        "cells_q_total": 36,
        "c1_t0_low_u_mean": round(sum(c1_t0_low_u_vals) / len(c1_t0_low_u_vals), 4),
        "c1_t0_u16_mean": round(sum(c1_t0_u16_vals) / len(c1_t0_u16_vals), 4),
        "small_u_cells_total": 12,
        "small_u_ci_contains_1": small_u_contains_1,
        "small_u_ci_excludes_05": small_u_excludes_05,
        "small_u_ci_excludes_1": small_u_excludes_1,
        "small_u_near_05_count": small_u_near_05,
        "small_u_dips_below_u64": small_u_dips_below_u64,
        "strict_monotone_series": strict_monotone_series,
        "neg_spearman_series": neg_spearman_series,
        "spearman_min": round(min(spearman_vals), 4),
        "spearman_max": round(max(spearman_vals), 4),
        "pav_low_u_min": round(pav_low_u_min, 4),
        "pav_u16_max": round(pav_u16_max, 4),
        "ivw_small2_q": ivw_small2[0],
        "ivw_small2_ci_lo": ivw_small2[1],
        "ivw_small2_ci_hi": ivw_small2[2],
        "ivw_small3_q": ivw_small3[0],
        "ivw_small3_ci_lo": ivw_small3[1],
        "ivw_small3_ci_hi": ivw_small3[2],
        "ivw_small4_q": ivw_small4[0],
        "ivw_small4_ci_lo": ivw_small4[1],
        "ivw_small4_ci_hi": ivw_small4[2],
        "ivw_u16_q": ivw_u16[0],
        "ivw_u16_ci_lo": ivw_u16[1],
        "ivw_u16_ci_hi": ivw_u16[2],
        "pow_b1_q_inf": pow_b1[0],
        "pow_b1_q_inf_ci_lo": pow_b1[1],
        "pow_b1_q_inf_ci_hi": pow_b1[2],
        "pow_b1_slope_a": pow_b1[3],
        "pow_b1_slope_a_ci_lo": pow_b1[4],
        "pow_b1_slope_a_ci_hi": pow_b1[5],
        "pow_b05_q_inf": pow_b05[0],
        "pow_b05_q_inf_ci_lo": pow_b05[1],
        "pow_b05_q_inf_ci_hi": pow_b05[2],
        "k32_j32_u512_q": round(cells[(32, 32, 0)]["q"], 4),
        "k32_j32_u512_ci_lo": round(cells[(32, 32, 0)]["lo"], 4),
        "k32_j32_u512_ci_hi": round(cells[(32, 32, 0)]["hi"], 4),
        "strict_supports": strict_supports,
        "strict_refutes": strict_refutes,
        "pooled_supports_q_to_1": pooled_supports_q_to_1,
        "verdict": verdict,
    }
    assert verdict == "inconclusive" and pooled_supports_q_to_1
    s_json = json.dumps(out, sort_keys=True)
    assert len(s_json.encode("utf-8")) < 6000
    print(s_json)


if __name__ == "__main__":
    main()
