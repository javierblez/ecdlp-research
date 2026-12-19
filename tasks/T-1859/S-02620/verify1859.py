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
            M = sum(r["M"] for r in data)
            S = sum(r["S"] for r in data)
            I = sum(r["I"] for r in data)
            R = sum(r["R"] for r in data)
            secs = [r["seconds"] for r in data]
            mean_s = sum(secs) / len(secs)
            sd_s = (sum((x - mean_s) ** 2 for x in secs) / (len(secs) - 1)) ** 0.5
            mean_adds = adds / len(data)
            sec_per_add = sum(r["seconds"] for r in data) / adds
            sec_add_vals = [r["seconds"] / r["adds"] for r in data]
            sd_sa = (sum((x - sec_per_add) ** 2 for x in sec_add_vals) / (len(sec_add_vals) - 1)) ** 0.5
            # per-addition field-op counts averaged over solves (unweighted)
            def mstep(key):
                vals = [r[key] / r["adds"] for r in data]
                return sum(vals) / len(vals)
            # curve-cluster bootstrap for seconds/solve and seconds/add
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
            print("CELL bits=%d A=%d n=%d M/step=%.4f S/step=%.4f I/step=%.4f R/step=%.4f sec/solve=%.4f sd=%.4f CI=[%.4f,%.4f] sec/add=%.3e sd=%.3e CI=[%.3e,%.3e] adds=%.0f adds/s=%.0f dps=%.0f escapes=%.0f" % (
                b, mode, x["n"], x["M_per_step"], x["S_per_step"], x["I_per_step"], x["R_per_step"],
                x["mean_solve_s"], x["sd_solve_s"], x["ci_solve_s"][0], x["ci_solve_s"][1],
                x["mean_sec_per_add"], x["sd_sec_per_add"], x["ci_sec_per_add"][0], x["ci_sec_per_add"][1],
                x["mean_adds"], x["adds_per_s"], x["mean_dps"], x["mean_escapes"]))

    # ---- operation-count separation A=6 vs A=1 ----
    for b in BITS:
        x1, x6 = cells[(b, 1)], cells[(b, 6)]
        dM = x6["M_per_step"] - x1["M_per_step"]
        assert 1.8 < dM < 2.25, dM
        assert abs(x6["S_per_step"] - x1["S_per_step"]) < 0.25
        assert abs(x6["I_per_step"] - 1.0) < 0.05 and abs(x1["I_per_step"] - 1.0) < 0.05

    # ---- paired net speedups in seconds per solve, additions ratio, break-even ----
    report = {}
    for b in BITS:
        pairs = {}
        for ci in range(NCUR):
            for ti in range(NTGT):
                vals = {m: by_key[(b, ci, ti, m)] for m in MODES}
                pairs[(ci, ti)] = vals
        def stat_ratio(ma, mb, s):
            rs = []
            for x in s:
                if x["mode"] != ma:
                    continue
                y = by_key[(x["bits"], x["curve"], x["target"], mb)]
                rs.append(x["seconds"] / y["seconds"])
            return sum(rs) / len(rs) if rs else None
        def stat_adds_ratio(ma, mb, s):
            rs = []
            for x in s:
                if x["mode"] != ma:
                    continue
                y = by_key[(x["bits"], x["curve"], x["target"], mb)]
                rs.append(x["adds"] / y["adds"])
            return sum(rs) / len(rs) if rs else None
        base_rows = [r for r in rows if r["bits"] == b]
        # curve id in bootstrap must be unique per (curve,target)? rows cluster by curve
        for name, ma, mb in (("A2_over_A1", 2, 1), ("A6_over_A1", 6, 1), ("A6_over_A2", 6, 2)):
            point_t = stat_ratio(ma, mb, base_rows)
            ci_t = boot(base_rows, lambda s, ma=ma, mb=mb: stat_ratio(ma, mb, s))
            point_n = stat_adds_ratio(ma, mb, base_rows)
            ci_n = boot(base_rows, lambda s, ma=ma, mb=mb: stat_adds_ratio(ma, mb, s))
            point_n_inv = stat_adds_ratio(mb, ma, base_rows)
            ci_n_inv = boot(base_rows, lambda s, ma=ma, mb=mb: stat_adds_ratio(mb, ma, s))
            # net speedup seconds/solve = time(mb)/time(ma) = 1 / time(ma)/time(mb) per pair mean
            point_sp = 1.0 / point_t
            ci_sp = [1.0 / ci_t[1], 1.0 / ci_t[0]]
            report["%d_%s" % (b, name)] = {"ratio_time": point_t, "ci_ratio": ci_t,
                                           "speedup_solve": point_sp, "ci_speedup": ci_sp,
                                           "ratio_adds": point_n, "ci_ratio_adds": ci_n,
                                           "ratio_adds_mb_over_ma": point_n_inv, "ci_ratio_adds_mb_over_ma": ci_n_inv}
            print("PAIR bits=%d %s: time_ratio=%.4f CI=[%.4f,%.4f] speedup_solve=%.4f CI=[%.4f,%.4f] adds_ratio=%.4f CI=[%.4f,%.4f]" % (
                b, name, point_t, ci_t[0], ci_t[1], point_sp, ci_sp[0], ci_sp[1], point_n, ci_n[0], ci_n[1]))
        x1, x6 = cells[(b, 1)], cells[(b, 6)]
        dM = x6["M_per_step"] - x1["M_per_step"]
        R = 1.0 / report["%d_A6_over_A1" % b]["ratio_adds"]  # N1/N6 in the paired-ratio metric
        t_step1 = x1["mean_sec_per_add"]
        c_star = t_step1 * (R - 1.0) / dM
        be = {"A1_step_s": t_step1, "A6_step_s": x6["mean_sec_per_add"],
              "extra_M_per_step_A6_vs_A1": dM, "adds_ratio_N1_over_N6": R,
              "break_even_extra_mul_s": c_star,
              "break_even_fraction_of_A1_step": c_star / t_step1,
              "break_even_vs_measured_extra_time_per_mul_s": (x6["mean_sec_per_add"] - t_step1) / dM}
        report["%d_breakeven" % b] = be
        print("BREAKEVEN bits=%d A1_step_s=%.3e A6_step_s=%.3e extraM=%.3f R_adds=%.3f c_star_s=%.3e c_star/step1=%.4f measured_extra_time_per_M=%.3e" % (
            b, t_step1, x6["mean_sec_per_add"], dM, R, c_star, c_star / t_step1, (x6["mean_sec_per_add"] - t_step1) / dM))

    out = {
        "ok": True, "task": "T-1859", "curves": 20, "rows": 120, "solves_ok": 120,
        "scalars_checked": 120,
        "cells": {"%d_%d" % (b, m): {k: round(v, 10) if isinstance(v, float) else v for k, v in cells[(b, m)].items() if k in ("M_per_step", "S_per_step", "I_per_step", "R_per_step", "mean_solve_s", "mean_sec_per_add", "mean_adds", "adds_per_s")} for b in BITS for m in MODES},
        "speedups": {k: {"speedup_solve": round(v["speedup_solve"], 4), "ci_speedup": [round(x, 4) for x in v["ci_speedup"]], "ratio_time": round(v["ratio_time"], 4), "ratio_adds_mb_over_ma": round(v["ratio_adds_mb_over_ma"], 4), "ci_ratio_adds_mb_over_ma": [round(x, 4) for x in v["ci_ratio_adds_mb_over_ma"]]} for k, v in report.items() if not k.endswith("breakeven")},
        "breakeven": {k: {kk: round(vv, 8) if isinstance(vv, float) else vv for kk, vv in v.items()} for k, v in report.items() if k.endswith("breakeven")},
        "net_speedup_A6_vs_A1_44": round(report["44_A6_over_A1"]["speedup_solve"], 4),
        "net_speedup_A6_vs_A1_48": round(report["48_A6_over_A1"]["speedup_solve"], 4),
        "adds_bound_sqrt6": round(math.sqrt(6.0), 4),
        "A_eff_verdict": "fold_pays_both_sizes" if min(report["44_A6_over_A1"]["speedup_solve"], report["48_A6_over_A1"]["speedup_solve"]) > 1.0 else "fold_does_not_pay_at_both_sizes",
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
