#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for T-2963 (uncensored dl16 detector & P6_(1,2)/(2,2) segregation)."""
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
JS = (8, 16, 32, 64)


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


def betabinom_ll(table_list, p_by_j, rho):
    ll = 0.0
    for _, J, r, k in table_list:
        p = p_by_j[J]
        if p <= 0.0 or p >= 1.0:
            continue
        if rho <= 1e-12:
            ll += r * math.log(p) + (k - r) * math.log(1.0 - p)
        else:
            m = (1.0 - rho) / rho
            a = p * m
            b = (1.0 - p) * m
            ll += (
                math.lgamma(r + a) + math.lgamma(k - r + b) - math.lgamma(k + a + b)
                - (math.lgamma(a) + math.lgamma(b) - math.lgamma(a + b))
            )
    return ll


def main():
    t0 = time.perf_counter()
    b64 = open("t2963_pack.b64", "r").read().strip()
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
    for _ in range(4800):
        ci, J, table, sidx, l8, l16, e16, dp = struct.unpack_from("<BBHBIIIB", raw, pos)
        pos += 18
        assert 0 <= ci < 20 and J in JS and 0 <= sidx < 12
        ji = JS.index(J)
        assert 11000 + 100 * ji <= table < 11000 + 100 * (ji + 1)
        assert (table - (11000 + 100 * ji)) // 5 == ci
        assert 0 <= dp <= 128
        key = (ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        rows.append((ci, J, table, sidx, l8, l16, e16, dp))
    assert pos == len(raw) and len(rows) == 4800

    # Part A: detector vs dl16 >= 500k and vs legacy J*l16 > 32M
    cm_dl = [0, 0, 0, 0]
    cm_leg = [0, 0, 0, 0]
    by_j_det = {}
    chasm = 0
    for J in JS:
        c_dl = [0, 0, 0, 0]
        c_lg = [0, 0, 0, 0]
        for ci, j, tbl, sidx, l8, l16, e16, dp in rows:
            if j != J:
                continue
            dl = l16 - l8
            if 100_000 <= dl <= 450_000:
                chasm += 1
            pred = (dp >= 6 and l16 > l8)
            t_dl = (dl >= 500_000)
            t_lg = (J * l16 > 32_000_000)
            i_dl = 0 if (pred and t_dl) else 1 if pred else 2 if t_dl else 3
            i_lg = 0 if (pred and t_lg) else 1 if pred else 2 if t_lg else 3
            c_dl[i_dl] += 1
            c_lg[i_lg] += 1
            cm_dl[i_dl] += 1
            cm_leg[i_lg] += 1
        by_j_det[str(J)] = {
            "dl": c_dl,
            "dl_prec": round(c_dl[0] / max(1, c_dl[0] + c_dl[1]), 4),
            "dl_rec": round(c_dl[0] / max(1, c_dl[0] + c_dl[2]), 4),
            "leg": c_lg,
            "leg_prec": round(c_lg[0] / max(1, c_lg[0] + c_lg[1]), 4),
        }

    prec_pool = cm_dl[0] / max(1, cm_dl[0] + cm_dl[1])
    prec_ci = wilson95(cm_dl[0], cm_dl[0] + cm_dl[1])
    rec_pool = cm_dl[0] / max(1, cm_dl[0] + cm_dl[2])
    rec_ci = wilson95(cm_dl[0], cm_dl[0] + cm_dl[2])
    prec_j8 = by_j_det["8"]["dl_prec"]

    # Part B: P6_(1,2) vs P6_(2,2) segregation within multi-P6 tables
    p_by_j = {}
    tbl_data = collections.defaultdict(list)
    tbl_curve = {}
    for J in JS:
        n1 = n2 = 0
        for ci, j, tbl, sidx, l8, l16, e16, dp in rows:
            if j != J or dp != 6:
                continue
            dl = l16 - l8
            if 1_200_000 <= dl <= 1_450_000:
                n1 += 1
                tbl_data[(J, tbl)].append(1)
                tbl_curve[(J, tbl)] = ci
            elif 2_500_000 <= dl <= 2_800_000:
                n2 += 1
                tbl_data[(J, tbl)].append(0)
                tbl_curve[(J, tbl)] = ci
        p_by_j[J] = n1 / (n1 + n2) if (n1 + n2) else 0.0

    multi = []
    seg_by_j = {}
    obs_tot = [0, 0, 0]
    exp_tot = [0.0, 0.0, 0.0]
    for J in JS:
        pj = p_by_j[J]
        qj = 1.0 - pj
        o = [0, 0, 0]
        e = [0.0, 0.0, 0.0]
        for (j, tbl), vs in tbl_data.items():
            if j != J or len(vs) < 2:
                continue
            r = sum(vs)
            k = len(vs)
            multi.append((tbl_curve[(j, tbl)], J, r, k))
            if r == k:
                o[0] += 1
            elif r == 0:
                o[1] += 1
            else:
                o[2] += 1
            p1k = pj ** k
            p2k = qj ** k
            e[0] += p1k
            e[1] += p2k
            e[2] += 1.0 - p1k - p2k
        for i in range(3):
            obs_tot[i] += o[i]
            exp_tot[i] += e[i]
        seg_by_j[str(J)] = {"p12": round(pj, 4), "obs": o, "exp": [round(x, 2) for x in e]}

    ratio_p12 = obs_tot[0] / exp_tot[0] if exp_tot[0] > 0 else 0.0

    # Curve-cluster bootstrap (2,000 resamples over 20 curves) for pooled pure_12 / E_iid
    by_curve = collections.defaultdict(lambda: [0, 0.0])
    for ci, J, r, k in multi:
        if r == k:
            by_curve[ci][0] += 1
        by_curve[ci][1] += p_by_j[J] ** k
    rng = random.Random(2963)
    boots = []
    for _ in range(2000):
        so = 0
        se = 0.0
        for _ in range(20):
            c = rng.randrange(20)
            so += by_curve[c][0]
            se += by_curve[c][1]
        if se > 0:
            boots.append(so / se)
    boots.sort()
    ci_lo = boots[int(0.025 * len(boots))]
    ci_hi = boots[int(0.975 * len(boots))]

    # Nested Beta-Binomial LRT (df=1: rho=0 vs rho in (0, 0.99))
    ll0 = betabinom_ll(multi, p_by_j, 0.0)
    best_ll, best_rho = ll0, 0.0
    for i in range(1, 99):
        rho = i * 0.01
        ll = betabinom_ll(multi, p_by_j, rho)
        if ll > best_ll:
            best_ll, best_rho = ll, rho
    for di in range(-10, 11):
        rho = max(0.001, min(0.995, best_rho + di * 0.001))
        ll = betabinom_ll(multi, p_by_j, rho)
        if ll > best_ll:
            best_ll, best_rho = ll, rho
    lrt = 2.0 * (best_ll - ll0)

    supports = (
        prec_pool >= 0.95
        and prec_ci[0] >= 0.92
        and prec_j8 >= 0.95
        and rec_pool >= 0.98
        and ratio_p12 >= 1.50
        and ci_lo > 1.25
        and obs_tot[2] < exp_tot[2]
        and lrt >= 15.1
    )
    refutes = (
        prec_pool < 0.85
        or (ci_lo <= 1.00 <= ci_hi and lrt < 3.84)
    )
    verdict = "supports" if supports else ("refutes" if refutes else "inconclusive")

    out = {
        "ok": True,
        "task": "T-2963",
        "runs": len(rows),
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "det_dl16": {
            "cm": cm_dl,
            "prec": round(prec_pool, 4),
            "prec_ci": prec_ci,
            "rec": round(rec_pool, 4),
            "rec_ci": rec_ci,
            "j8_prec": prec_j8,
            "chasm_100k_450k": chasm,
        },
        "det_legacy": {
            "cm": cm_leg,
            "prec": round(cm_leg[0] / max(1, cm_leg[0] + cm_leg[1]), 4),
        },
        "by_j_det": by_j_det,
        "seg": {
            "multi_tables": len(multi),
            "obs": obs_tot,
            "exp_iid": [round(x, 2) for x in exp_tot],
            "pure12_ratio": round(ratio_p12, 4),
            "pure12_ci95": [round(ci_lo, 4), round(ci_hi, 4)],
            "bb_rho": round(best_rho, 4),
            "lrt": round(lrt, 2),
            "by_j": seg_by_j,
        },
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
