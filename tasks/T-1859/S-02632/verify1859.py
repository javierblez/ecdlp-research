# T-1859 stdlib verifier: certifies 20 fresh j=0 pseudo-Mersenne curves,
# checks every recovered scalar by [k]P=Q, recomputes field-op counts per
# walk step, wall-clock seconds per addition and per solve, cluster-bootstrap
# CIs over curves, net speedups and the order-6 break-even multiplication cost.
import csv
import json
import math
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
B_BOOT = 2000
SEED = 20261219
MODES = (1, 2, 6)
BITS = (44, 48)
NCUR = 10
NTGT = 2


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
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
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
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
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


def sm64(x):
    MASK = (1 << 64) - 1
    x = (x + 0x9e3779b97f4a7c15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK
    return z ^ (z >> 31)


def ktrue_of(bits, ci, ti, r):
    ks = (1859 * 1000003 + bits * 7919 + ci * 131071 + ti * 101) & ((1 << 64) - 1)
    return 1 + sm64(ks) % (r - 1)


def boot(data, statfn, B=B_BOOT):
    rng = random.Random(SEED)
    clusters = sorted({r["curve"] for r in data})
    groups = {c: [r for r in data if r["curve"] == c] for c in clusters}
    vals = []
    for _ in range(B):
        samp = []
        for _ in range(len(clusters)):
            samp.extend(groups[rng.choice(clusters)])
        v = statfn(samp)
        if v is not None and math.isfinite(v):
            vals.append(v)
    vals.sort()
    n = len(vals)
    assert n >= B // 2
    return [vals[int(0.025 * n)], vals[int(0.975 * n)]]


def main():
    curves = json.load(open(os.path.join(HERE, "curves1859.json"), encoding="ascii"))
    rows = list(csv.DictReader(open(os.path.join(HERE, "rows1859.csv"), encoding="ascii")))
    for r in rows:
        for k in list(r.keys()):
            r[k] = float(r[k]) if k in ("seconds",) else int(r[k])
    by_key = {}
    for r in rows:
        key = (r["bits"], r["curve"], r["target"], r["mode"])
        assert key not in by_key
        by_key[key] = r
    assert len(rows) == 2 * NCUR * NTGT * 3 == 120

    # ---- curve certificates ----
    cby = {}
    for b in BITS:
        cs = curves["curves"][str(b)]
        assert len(cs) == NCUR
        for ci, c in enumerate(cs):
            p, r = c["p"], c["r"]
            assert p.bit_length() == b and p == (1 << b) - c["c"] and is_prime(p)
            assert p % 3 == 1 and is_prime(r)
            assert p + 1 - r == c["t"]
            assert abs(c["t"]) <= 2 * math.isqrt(p) + 1
            assert 2 * r > p + 1 + 2 * math.isqrt(p)
            beta = c["beta"] % p
            assert beta != 1 and pow(beta, 3, p) == 1 and (beta * beta + beta + 1) % p == 0
            lam = c["lam"] % r
            assert lam != 1 and pow(lam, 3, r) == 1 and (lam * lam + lam + 1) % r == 0
            a, bb = c["a"], c["b"]
            P = tuple(c["P"])
            assert a == 0 and (P[1] * P[1] - P[0] ** 3 - bb) % p == 0
            assert ec_mul(r, P, p) is None
            assert ec_mul(lam, P, p) == ((beta * P[0]) % p, P[1])
            cby[(b, ci)] = c

    # ---- all recovered scalars checked [k]P=Q ----
    for r in rows:
        c = cby[(r["bits"], r["curve"])]
        assert r["ok"] == 1 and r["adds"] > 0 and r["dps"] > 0
        kt = ktrue_of(r["bits"], r["curve"], r["target"], c["r"])
        assert r["kout"] == kt
        P = tuple(c["P"])
        Q = ec_mul(kt, P, c["p"])
        assert ec_mul(r["kout"], P, c["p"]) == Q

    # ---- per-cell field-op counts per walk step ----
    cells = {}
    for b in BITS:
        for mode in MODES:
            data = [r for r in rows if r["bits"] == b and r["mode"] == mode]
            adds = sum(r["adds"] for r in data)
            secs = [r["seconds"] for r in data]
            mean_s = sum(secs) / len(secs)
            sd_s = (sum((x - mean_s) ** 2 for x in secs) / (len(secs) - 1)) ** 0.5
            mean_adds = adds / len(data)
            sec_per_add = sum(r["seconds"] for r in data) / adds
            sec_add_vals = [r["seconds"] / r["adds"] for r in data]
            sd_sa = (sum((x - sec_per_add) ** 2 for x in sec_add_vals) / (len(sec_add_vals) - 1)) ** 0.5
            def mstep(key):
                vals = [r[key] / r["adds"] for r in data]
                return sum(vals) / len(vals)
            ci_s = boot(data, lambda s: sum(x["seconds"] for x in s) / len(s))
            ci_a = boot(data, lambda s: sum(x["seconds"] for x in s) / sum(x["adds"] for x in s))
            cells[(b, mode)] = {
                "n": len(data), "M_per_step": mstep("M"), "S_per_step": mstep("S"),
                "I_per_step": mstep("I"), "R_per_step": mstep("R"),
                "mean_solve_s": mean_s, "sd_solve_s": sd_s, "ci_solve_s": ci_s,
                "mean_sec_per_add": sec_per_add, "sd_sec_per_add": sd_sa, "ci_sec_per_add": ci_a,
                "mean_adds": mean_adds, "adds_per_s": adds / sum(r["seconds"] for r in data),
                "mean_dps": sum(r["dps"] for r in data) / len(data),
                "mean_escapes": sum(r["escapes"] for r in data) / len(data),
                "mean_restarts": sum(r["restarts"] for r in data) / len(data),
                "mean_useless": sum(r["useless"] for r in data) / len(data),
            }
    for b in BITS:
        for mode in MODES:
            x = cells[(b, mode)]
            print("CELL bits=%d A=%d n=%d M/step=%.4f S/step=%.4f I/step=%.4f R/step=%.4f sec/solve=%.4f sd=%.4f CI=[%.4f,%.4f] sec/add=%.3e sd=%.3e CI=[%.3e,%.3e] adds=%.0f adds/s=%.0f dps=%.0f escapes=%.0f restarts=%.2f useless=%.2f" % (
                b, mode, x["n"], x["M_per_step"], x["S_per_step"], x["I_per_step"], x["R_per_step"],
                x["mean_solve_s"], x["sd_solve_s"], x["ci_solve_s"][0], x["ci_solve_s"][1],
                x["mean_sec_per_add"], x["sd_sec_per_add"], x["ci_sec_per_add"][0], x["ci_sec_per_add"][1],
                x["mean_adds"], x["adds_per_s"], x["mean_dps"], x["mean_escapes"], x["mean_restarts"], x["mean_useless"]))

    # ---- operation-count separation A=6 vs A=1 ----
    for b in BITS:
        x1, x6 = cells[(b, 1)], cells[(b, 6)]
        dM = x6["M_per_step"] - x1["M_per_step"]
        assert 1.8 < dM < 2.25, dM
        assert abs(x6["S_per_step"] - x1["S_per_step"]) < 0.25
        assert abs(x6["I_per_step"] - 1.0) < 0.05 and abs(x1["I_per_step"] - 1.0) < 0.05

    def sig(v, n=7):
        return float(f"{v:.{n}g}")

    # ---- paired and mean-ratio speedups, additions ratios, break-even variants ----
    report = {}
    for b in BITS:
        base_rows = [r for r in rows if r["bits"] == b]
        def stat_pair_ratio_time(ma, mb, s):
            rs = []
            for x in s:
                if x["mode"] != ma:
                    continue
                y = by_key[(x["bits"], x["curve"], x["target"], mb)]
                rs.append(x["seconds"] / y["seconds"])
            return sum(rs) / len(rs) if rs else None
        def stat_pair_ratio_adds(ma, mb, s):
            rs = []
            for x in s:
                if x["mode"] != ma:
                    continue
                y = by_key[(x["bits"], x["curve"], x["target"], mb)]
                rs.append(x["adds"] / y["adds"])
            return sum(rs) / len(rs) if rs else None
        def stat_mean_time_ratio(ma, mb, s):
            a = [x["seconds"] for x in s if x["mode"] == ma]
            c = [x["seconds"] for x in s if x["mode"] == mb]
            return (sum(a) / len(a)) / (sum(c) / len(c)) if a and c else None
        def stat_mean_adds_ratio(ma, mb, s):
            a = [x["adds"] for x in s if x["mode"] == ma]
            c = [x["adds"] for x in s if x["mode"] == mb]
            return (sum(a) / len(a)) / (sum(c) / len(c)) if a and c else None
        for name, ma, mb in (("A2_over_A1", 2, 1), ("A6_over_A1", 6, 1), ("A6_over_A2", 6, 2)):
            pr_t = stat_pair_ratio_time(ma, mb, base_rows)
            ci_pr_t = boot(base_rows, lambda s, ma=ma, mb=mb: stat_pair_ratio_time(ma, mb, s))
            pr_sp = 1.0 / pr_t
            ci_pr_sp = [1.0 / ci_pr_t[1], 1.0 / ci_pr_t[0]]
            mr_t = stat_mean_time_ratio(ma, mb, base_rows)
            ci_mr_t = boot(base_rows, lambda s, ma=ma, mb=mb: stat_mean_time_ratio(ma, mb, s))
            mr_sp = 1.0 / mr_t
            ci_mr_sp = [1.0 / ci_mr_t[1], 1.0 / ci_mr_t[0]]
            pr_n = stat_pair_ratio_adds(ma, mb, base_rows)
            ci_pr_n = boot(base_rows, lambda s, ma=ma, mb=mb: stat_pair_ratio_adds(ma, mb, s))
            inv_pr_n = 1.0 / pr_n
            ci_inv_pr_n = [1.0 / ci_pr_n[1], 1.0 / ci_pr_n[0]]
            mr_n = stat_mean_adds_ratio(ma, mb, base_rows)
            ci_mr_n = boot(base_rows, lambda s, ma=ma, mb=mb: stat_mean_adds_ratio(ma, mb, s))
            mr_adds_speedup = 1.0 / mr_n
            ci_mr_adds_speedup = [1.0 / ci_mr_n[1], 1.0 / ci_mr_n[0]]
            arith_adds_speedup = stat_pair_ratio_adds(mb, ma, base_rows)
            ci_arith_adds_speedup = boot(base_rows, lambda s, ma=ma, mb=mb: stat_pair_ratio_adds(mb, ma, s))
            report["%d_%s" % (b, name)] = {
                "paired_mean_time_ratio_ma_over_mb": pr_t, "ci_paired_mean_time_ratio": ci_pr_t,
                "paired_speedup_1_over_mean_time_ratio": pr_sp, "ci_paired_speedup": ci_pr_sp,
                "mean_time_ratio_ma_over_mb": mr_t, "ci_mean_time_ratio": ci_mr_t,
                "mean_time_speedup_mb_over_ma": mr_sp, "ci_mean_time_speedup": ci_mr_sp,
                "paired_mean_adds_ratio_ma_over_mb": pr_n, "ci_paired_mean_adds_ratio": ci_pr_n,
                "inverse_paired_mean_adds_speedup_mb_over_ma": inv_pr_n, "ci_inverse_paired_mean_adds_speedup": ci_inv_pr_n,
                "mean_adds_ratio_ma_over_mb": mr_n, "ci_mean_adds_ratio": ci_mr_n,
                "mean_adds_speedup_mb_over_ma": mr_adds_speedup, "ci_mean_adds_speedup": ci_mr_adds_speedup,
                "arithmetic_mean_paired_adds_speedup_mb_over_ma": arith_adds_speedup, "ci_arithmetic_mean_paired_adds_speedup": ci_arith_adds_speedup,
            }
            print("PAIR bits=%d %s: paired_time_ratio=%.4f CI=[%.4f,%.4f] paired_speedup=%.4f CI=[%.4f,%.4f] mean_time_ratio=%.4f CI=[%.4f,%.4f] mean_time_speedup=%.4f CI=[%.4f,%.4f] paired_adds_ratio=%.4f CI=[%.4f,%.4f] inv_paired_adds_speedup=%.4f CI=[%.4f,%.4f] mean_adds_ratio=%.4f CI=[%.4f,%.4f] mean_adds_speedup=%.4f CI=[%.4f,%.4f] arith_mean_adds_speedup=%.4f CI=[%.4f,%.4f]" % (
                b, name, pr_t, ci_pr_t[0], ci_pr_t[1], pr_sp, ci_pr_sp[0], ci_pr_sp[1],
                mr_t, ci_mr_t[0], ci_mr_t[1], mr_sp, ci_mr_sp[0], ci_mr_sp[1],
                pr_n, ci_pr_n[0], ci_pr_n[1], inv_pr_n, ci_inv_pr_n[0], ci_inv_pr_n[1],
                mr_n, ci_mr_n[0], ci_mr_n[1], mr_adds_speedup, ci_mr_adds_speedup[0], ci_mr_adds_speedup[1],
                arith_adds_speedup, ci_arith_adds_speedup[0], ci_arith_adds_speedup[1]))
        x1, x6 = cells[(b, 1)], cells[(b, 6)]
        dM = x6["M_per_step"] - x1["M_per_step"]
        t1 = x1["mean_sec_per_add"]; t6 = x6["mean_sec_per_add"]
        rep61 = report["%d_A6_over_A1" % b]
        # Three coherent break-even definitions, each with its matching additions estimator:
        # 1) paired reciprocal of mean(N6/N1): condition mean(N6/N1)*(t6/t1)=1
        R_paired = rep61["inverse_paired_mean_adds_speedup_mb_over_ma"]
        # 2) ratio of mean additions mean(N1)/mean(N6): condition (meanN1/meanN6)*(t6/t1)=1
        R_mean = rep61["mean_adds_speedup_mb_over_ma"]
        # 3) arithmetic mean paired ratio mean(N1/N6) (reported for completeness; not matched to the paired time estimator)
        R_arith = rep61["arithmetic_mean_paired_adds_speedup_mb_over_ma"]
        def be_pair(R):
            cstar = t1 * (R - 1.0) / dM
            return {"R_adds_speedup": sig(R), "c_star_s_per_extra_mul": sig(cstar), "c_star_over_A1_step": sig(cstar / t1)}
        v1 = be_pair(R_paired); v2 = be_pair(R_mean); v3 = be_pair(R_arith)
        be = {"A1_step_s": sig(t1), "A6_step_s": sig(t6), "extra_M_per_step_A6_vs_A1": sig(dM),
              "measured_extra_time_per_extra_M_s": sig((t6 - t1) / dM),
              "paired_reciprocal_estimator": v1,
              "ratio_of_mean_estimator": v2,
              "arithmetic_mean_paired_ratio_estimator": v3}
        report["%d_breakeven" % b] = be
        print("BREAKEVEN bits=%d A1_step_s=%.4e A6_step_s=%.4e extraM=%.4f measured_extra_time_per_M=%.4e | paired_recip R=%.4f c*=%.4e c*/t1=%.4f | ratio_means R=%.4f c*=%.4e c*/t1=%.4f | arith_mean R=%.4f c*=%.4e c*/t1=%.4f" % (
            b, t1, t6, dM, (t6 - t1) / dM,
            R_paired, v1["c_star_s_per_extra_mul"], v1["c_star_over_A1_step"],
            R_mean, v2["c_star_s_per_extra_mul"], v2["c_star_over_A1_step"],
            R_arith, v3["c_star_s_per_extra_mul"], v3["c_star_over_A1_step"]))

    def sigv(v, n=7):
        if isinstance(v, float):
            return sig(v, n)
        if isinstance(v, list):
            return [sigv(x, n) for x in v]
        if isinstance(v, dict):
            return {k: sigv(x, n) for k, x in v.items()}
        return v
    out = {
        "ok": True, "task": "T-1859", "curves": 20, "rows": 120, "solves_ok": 120,
        "scalars_checked": 120,
        "cells": {"%d_%d" % (b, m): sigv({k: v for k, v in cells[(b, m)].items() if k in ("M_per_step", "S_per_step", "I_per_step", "R_per_step", "mean_solve_s", "mean_sec_per_add", "mean_adds", "adds_per_s", "mean_restarts", "mean_useless")}, 7) for b in BITS for m in MODES},
        "estimators": sigv({k: v for k, v in report.items() if not k.endswith("breakeven")}, 7),
        "breakeven": sigv({k: v for k, v in report.items() if k.endswith("breakeven")}, 7),
        "net_speedup_paired_A6_vs_A1_44": sig(report["44_A6_over_A1"]["paired_speedup_1_over_mean_time_ratio"], 5),
        "net_speedup_paired_A6_vs_A1_48": sig(report["48_A6_over_A1"]["paired_speedup_1_over_mean_time_ratio"], 5),
        "ratio_of_mean_time_speedup_A6_vs_A1_44": sig(report["44_A6_over_A1"]["mean_time_speedup_mb_over_ma"], 5),
        "ratio_of_mean_time_speedup_A6_vs_A1_48": sig(report["48_A6_over_A1"]["mean_time_speedup_mb_over_ma"], 5),
        "adds_bound_sqrt6": sig(math.sqrt(6.0), 5),
        "A_eff_verdict": "fold_pays_both_sizes" if min(report["44_A6_over_A1"]["paired_speedup_1_over_mean_time_ratio"], report["48_A6_over_A1"]["paired_speedup_1_over_mean_time_ratio"]) > 1.0 else "fold_does_not_pay_at_both_sizes",
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
