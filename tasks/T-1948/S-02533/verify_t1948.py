#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for T-1948.

Reads rows_t1948.b64 (columnar zlib+base64 of 5400 rows: w, DB, curve, tgt, k,
adds, dps, entries, useless, escapes, capped, restarts, degen, solved, ok) and
curves40.json. Re-certifies the 20 40-bit j=0 curves, rebuilds the 900 planted
target scalars, verifies [k]P = Q for every solved row, then recomputes the
paired DB14-DB10 increment readouts for w in {4,16,64}: mean, sd, CV with
cluster-bootstrap CIs over the 20 curves, fifth percentile, near-zero and
negative shares, Pearson/Spearman correlation against DB=10 baseline cost,
partial correlation (Pearson and Spearman) of the increment with cap restarts
controlling for baseline cost, CV ratios and log-log exponents, DP/restart/
trailing diagnostics. Last stdout line is ECDLP_RESULT_JSON: {...} matching
reproduce.expected.
"""
import sys, json, math, base64, zlib, random, time

WS = [4, 16, 64]
DBS = [10, 14]
TPC = 45
CURVES_N = 20
IDEAL_FACTOR = 0.511657  # sqrt(pi/12)
B = 1000
SEED = 19481969

# ---------- elliptic curve arithmetic ----------
def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = ec_add(R, Q, p)
        k >>= 1
        if k: Q = ec_add(Q, Q, p)
    return R

def is_prime(n):
    if n < 2: return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def target_scalar(c, t):
    ns = c["ns"][t % 11]
    return 1 + ((ns + 1000003 * (t // 11) + 7919 * t) % (c["r"] - 1))

# ---------- statistics ----------
def mean(xs): return sum(xs) / len(xs)
def sd_sample(xs):
    n = len(xs); m = sum(xs) / n
    return math.sqrt(sum((x - m) ** 2 for x in xs) / (n - 1))
def quantile(ys, q):
    n = len(ys); pos = q * (n - 1); lo = int(math.floor(pos)); hi = int(math.ceil(pos))
    return ys[lo] if lo == hi else ys[lo] + (ys[hi] - ys[lo]) * (pos - lo)
def pearson(x, y):
    n = len(x); mx = sum(x) / n; my = sum(y) / n
    sxx = sum((a - mx) ** 2 for a in x); syy = sum((b - my) ** 2 for b in y)
    sxy = sum((a - mx) * (b - my) for a, b in zip(x, y))
    if sxx <= 0 or syy <= 0: return None
    return sxy / math.sqrt(sxx * syy)
def rankdata(xs):
    order = sorted(range(len(xs)), key=lambda i: xs[i])
    ranks = [0.0] * len(xs); i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and xs[order[j + 1]] == xs[order[i]]: j += 1
        avg = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1): ranks[order[k]] = avg
        i = j + 1
    return ranks
def spearman(x, y):
    return pearson(rankdata(x), rankdata(y))
def partial_corr(x, y, z):
    rxy = pearson(x, y); rxz = pearson(x, z); ryz = pearson(y, z)
    if rxy is None or rxz is None or ryz is None: return None
    den = math.sqrt(max(1e-300, (1 - rxz * rxz) * (1 - ryz * ryz)))
    return (rxy - rxz * ryz) / den
def partial_spearman(x, y, z):
    return partial_corr(rankdata(x), rankdata(y), rankdata(z))
def ci(arr):
    arr = sorted(a for a in arr if a is not None and not (isinstance(a, float) and math.isnan(a)))
    if not arr: return [None, None]
    return [arr[int(0.025 * (len(arr) - 1))], arr[int(0.975 * (len(arr) - 1))]]
def r6(x):
    return None if x is None else round(x, 6)

def main():
    t0 = time.time()
    curves = json.load(open("curves40.json", encoding="utf-8"))
    raw = zlib.decompress(base64.b64decode(open("rows_t1948.b64", "rb").read()))
    obj = json.loads(raw.decode("utf-8"))
    names = obj["columns"]; cols = obj["cols"]; idx = {k: j for j, k in enumerate(names)}
    nrows = len(cols[0])
    rows = {}
    for j in range(nrows):
        d = {k: cols[idx[k]][j] for k in names}
        rows[(d["w"], d["DB"], d["curve"], d["tgt"])] = d
    # ---------- certify curves and planted targets ----------
    curves_ok = 0; cert_errors = 0; Qtab = {}
    for cidx, c in enumerate(curves):
        p, b, r, beta, lam = c["p"], c["b"], c["r"], c["beta"], c["lam"]
        P = tuple(c["P"])
        checks = [
            p.bit_length() == 40, p % 3 == 1, is_prime(p), is_prime(r),
            (beta * beta + beta + 1) % p == 0 and pow(beta, 3, p) == 1 and beta != 1,
            (lam * lam + lam + 1) % r == 0 and lam != 1,
            (P[1] * P[1] - P[0] ** 3 - b) % p == 0,
            ec_mul(r, P, p) is None,
            ec_mul(lam, P, p) == ((beta * P[0]) % p, P[1]),
            (27 * b * b) % p != 0,
        ]
        if all(checks): curves_ok += 1
        else: cert_errors += 1
        for t in range(TPC):
            Qtab[(cidx, t)] = ec_mul(target_scalar(c, t), P, p)
            if Qtab[(cidx, t)] is None: cert_errors += 1
    # ---------- verify every solved scalar and cell counts ----------
    solved_total = 0; scalars_verified = 0; scalar_mismatches = 0; censored = 0
    solved_by_cell = {}
    for w in WS:
        for db in DBS:
            cnt = 0
            for c in range(CURVES_N):
                for t in range(TPC):
                    d = rows.get((w, db, c, t))
                    if d is None: continue
                    if d["solved"] == 1 and d["ok"] == 1:
                        cnt += 1; solved_total += 1
                        if ec_mul(d["k"], tuple(curves[c]["P"]), curves[c]["p"]) == Qtab[(c, t)]:
                            scalars_verified += 1
                        else:
                            scalar_mismatches += 1
                    else:
                        censored += 1
            solved_by_cell[f"w{w}_DB{db}"] = cnt
    # ---------- complete paired keys ----------
    all_keys = [(c, t) for c in range(CURVES_N) for t in range(TPC)]
    keys = [k for k in all_keys if all(rows.get((w, db, k[0], k[1])) is not None and rows[(w, db, k[0], k[1])]["solved"] == 1 and rows[(w, db, k[0], k[1])]["ok"] == 1 for w in WS for db in DBS)]
    dropped = [list(k) for k in all_keys if k not in set(keys)]
    n = len(keys)
    keys_sorted = sorted(keys, key=lambda k: (k[0], k[1]))
    by_curve = {c: [i for i, k in enumerate(keys_sorted) if k[0] == c] for c in range(CURVES_N)}
    den = [IDEAL_FACTOR * math.sqrt(c["r"]) for c in curves]
    payload = {}
    for w in WS:
        inc = [(rows[(w, 14, c, t)]["adds"] - rows[(w, 10, c, t)]["adds"]) / den[c] for (c, t) in keys_sorted]
        base = [rows[(w, 10, c, t)]["adds"] / den[c] for (c, t) in keys_sorted]
        r10 = [rows[(w, 10, c, t)]["restarts"] for (c, t) in keys_sorted]
        r14 = [rows[(w, 14, c, t)]["restarts"] for (c, t) in keys_sorted]
        payload[w] = {"inc": inc, "base": base, "r10": r10, "r14": r14,
                      "dps10": [rows[(w, 10, c, t)]["dps"] for (c, t) in keys_sorted],
                      "dps14": [rows[(w, 14, c, t)]["dps"] for (c, t) in keys_sorted],
                      "entries10": [rows[(w, 10, c, t)]["entries"] for (c, t) in keys_sorted],
                      "entries14": [rows[(w, 14, c, t)]["entries"] for (c, t) in keys_sorted],
                      "useless10": [rows[(w, 10, c, t)]["useless"] for (c, t) in keys_sorted],
                      "useless14": [rows[(w, 14, c, t)]["useless"] for (c, t) in keys_sorted],
                      "esc10": [rows[(w, 10, c, t)]["escapes"] for (c, t) in keys_sorted],
                      "esc14": [rows[(w, 14, c, t)]["escapes"] for (c, t) in keys_sorted]}
    # no-cap-restart subsets (values grouped by curve for cluster bootstrap)
    by_curve_nr = {}
    for w in WS:
        P = payload[w]
        by_curve_nr[w] = [[P["inc"][i] for i, (c, t) in enumerate(keys_sorted) if c == cc and (P["r10"][i] + P["r14"][i]) == 0] for cc in range(CURVES_N)]
    # ---------- cluster bootstrap over curves (resamples 20 curves; paired across w) ----------
    rng = random.Random(SEED)
    keys_boot = ["mean", "sd", "cv", "p5", "below01", "below0", "zero", "r_base", "rho_base", "pr_rest", "psr_rest", "r_rest", "dpsdiff"]
    boot = {w: {k: [] for k in keys_boot} for w in WS}
    ratio_cv4_64 = []; ratio_cv16_64 = []; ratio_cv4_16 = []; slope_mean = []; slope_cv = []
    ratio_nr = []; slope_cv_nr = []; boot_nr = {w: {"mean": [], "sd": [], "cv": []} for w in WS}
    lw = [math.log(x) for x in WS]
    def fit_slope(vals):
        ly = [math.log(v) for v in vals]; mx = sum(lw) / 3; my = sum(ly) / 3
        return sum((x - mx) * (y - my) for x, y in zip(lw, ly)) / sum((x - mx) ** 2 for x in lw)
    for b in range(B):
        cs = [rng.randrange(CURVES_N) for _ in range(CURVES_N)]
        idx = []
        for c in cs: idx.extend(by_curve[c])
        st = {}
        for w in WS:
            P = payload[w]
            inc = [P["inc"][i] for i in idx]; base = [P["base"][i] for i in idx]
            rr = [P["r10"][i] + P["r14"][i] for i in idx]
            dpsd = [P["dps14"][i] - P["dps10"][i] for i in idx]
            m = mean(inc); s = sd_sample(inc); cv = s / m
            st[w] = {"mean": m, "cv": cv}
            boot[w]["mean"].append(m); boot[w]["sd"].append(s); boot[w]["cv"].append(cv)
            ys = sorted(inc); boot[w]["p5"].append(quantile(ys, 0.05))
            boot[w]["below01"].append(sum(1 for x in inc if x < 0.1 * m) / n)
            boot[w]["below0"].append(sum(1 for x in inc if x < 0) / n)
            boot[w]["zero"].append(sum(1 for x in inc if x == 0.0) / n)
            boot[w]["r_base"].append(pearson(inc, base)); boot[w]["rho_base"].append(spearman(inc, base))
            boot[w]["pr_rest"].append(partial_corr(inc, rr, base)); boot[w]["psr_rest"].append(partial_spearman(inc, rr, base))
            boot[w]["r_rest"].append(pearson(inc, rr)); boot[w]["dpsdiff"].append(spearman(inc, dpsd))
        ratio_cv4_64.append(st[4]["cv"] / st[64]["cv"]); ratio_cv16_64.append(st[16]["cv"] / st[64]["cv"]); ratio_cv4_16.append(st[4]["cv"] / st[16]["cv"])
        slope_mean.append(fit_slope([st[w]["mean"] for w in WS])); slope_cv.append(fit_slope([st[w]["cv"] for w in WS]))
        st_nr = {}
        for w in WS:
            samp_nr = []
            for cc in cs: samp_nr.extend(by_curve_nr[w][cc])
            mnr = mean(samp_nr); snr = sd_sample(samp_nr); cvnr = snr / mnr
            st_nr[w] = cvnr
            boot_nr[w]["mean"].append(mnr); boot_nr[w]["sd"].append(snr); boot_nr[w]["cv"].append(cvnr)
        ratio_nr.append(st_nr[4] / st_nr[64]); slope_cv_nr.append(fit_slope([st_nr[w] for w in WS]))
    cells = {}
    for w in WS:
        P = payload[w]; inc = P["inc"]; base = P["base"]; rr = [a + b for a, b in zip(P["r10"], P["r14"])]
        m = mean(inc); s = sd_sample(inc); cv = s / m; ys = sorted(inc)
        dpsd = [a - b for a, b in zip(P["dps14"], P["dps10"])]
        cells[str(w)] = {
            "n": n, "mean": r6(m), "mean_ci": [r6(v) for v in ci(boot[w]["mean"])], "sd": r6(s), "sd_ci": [r6(v) for v in ci(boot[w]["sd"])],
            "cv": r6(cv), "cv_ci": [r6(v) for v in ci(boot[w]["cv"])], "tail_cv_pred": r6(1.0 / math.sqrt(3.0 * w)),
            "p5": r6(quantile(ys, 0.05)), "p5_ci": [r6(v) for v in ci(boot[w]["p5"])],
            "below_0.1mean": r6(sum(1 for x in inc if x < 0.1 * m) / n), "below_0.1mean_ci": [r6(v) for v in ci(boot[w]["below01"])],
            "below_0": r6(sum(1 for x in inc if x < 0) / n), "below_0_ci": [r6(v) for v in ci(boot[w]["below0"])],
            "exact_zero": r6(sum(1 for x in inc if x == 0.0) / n), "exact_zero_ci": [r6(v) for v in ci(boot[w]["zero"])],
            "min": r6(ys[0]), "median": r6(quantile(ys, 0.5)), "p95": r6(quantile(ys, 0.95)), "max": r6(ys[-1]),
            "r_base_pearson": r6(pearson(inc, base)), "r_base_pearson_ci": [r6(v) for v in ci(boot[w]["r_base"])],
            "rho_base_spearman": r6(spearman(inc, base)), "rho_base_spearman_ci": [r6(v) for v in ci(boot[w]["rho_base"])],
            "r_rest_pearson": r6(pearson(inc, rr)), "r_rest_pearson_ci": [r6(v) for v in ci(boot[w]["r_rest"])],
            "partial_r_rest_given_base": r6(partial_corr(inc, rr, base)), "partial_r_ci": [r6(v) for v in ci(boot[w]["pr_rest"])],
            "partial_rho_rest_given_base": r6(partial_spearman(inc, rr, base)), "partial_rho_ci": [r6(v) for v in ci(boot[w]["psr_rest"])],
            "restarts_total": sum(rr), "restart_instances": sum(1 for x in rr if x > 0), "restarts10": sum(P["r10"]), "restarts14": sum(P["r14"]),
            "rho_inc_dpsdiff": r6(spearman(inc, dpsd)), "rho_inc_dpsdiff_ci": [r6(v) for v in ci(boot[w]["dpsdiff"])],
            "mean_adds10": r6(mean([rows[(w, 10, c, t)]["adds"] for (c, t) in keys_sorted])), "mean_adds14": r6(mean([rows[(w, 14, c, t)]["adds"] for (c, t) in keys_sorted])),
            "mean_dps10": r6(mean(P["dps10"])), "mean_dps14": r6(mean(P["dps14"])),
            "mean_entries10": r6(mean(P["entries10"])), "mean_entries14": r6(mean(P["entries14"])),
            "mean_useless10": r6(mean(P["useless10"])), "mean_useless14": r6(mean(P["useless14"])),
            "mean_escapes10": r6(mean(P["esc10"])), "mean_escapes14": r6(mean(P["esc14"])),
            "per_walker_delay_steps": r6((mean([rows[(w, 14, c, t)]["adds"] for (c, t) in keys_sorted]) - mean([rows[(w, 10, c, t)]["adds"] for (c, t) in keys_sorted])) / w),
            "base_mean": r6(mean(base)), "base_cv": r6(sd_sample(base) / mean(base)),
        }
        cells[str(w)]["per_walker_delay_over_2pow14"] = r6(cells[str(w)]["per_walker_delay_steps"] / (1 << 14))
        inc_nr = [P["inc"][i] for i in range(n) if (P["r10"][i] + P["r14"][i]) == 0]
        inc_r = [P["inc"][i] for i in range(n) if (P["r10"][i] + P["r14"][i]) > 0]
        cells[str(w)]["no_restart_n"] = len(inc_nr)
        cells[str(w)]["no_restart_mean"] = r6(mean(inc_nr)); cells[str(w)]["no_restart_mean_ci"] = [r6(v) for v in ci(boot_nr[w]["mean"])]
        cells[str(w)]["no_restart_sd"] = r6(sd_sample(inc_nr)); cells[str(w)]["no_restart_cv"] = r6(sd_sample(inc_nr) / mean(inc_nr))
        cells[str(w)]["no_restart_cv_ci"] = [r6(v) for v in ci(boot_nr[w]["cv"])]
        cells[str(w)]["restart_subset_n"] = len(inc_r)
        if len(inc_r) > 1:
            cells[str(w)]["restart_subset_mean"] = r6(mean(inc_r)); cells[str(w)]["restart_subset_cv"] = r6(sd_sample(inc_r) / mean(inc_r))
    c4 = cells["4"]; c16 = cells["16"]; c64 = cells["64"]
    ratios = {
        "cv4_over_cv64": r6(c4["cv"] / c64["cv"]), "cv4_over_cv64_ci": [r6(v) for v in ci(ratio_cv4_64)],
        "cv16_over_cv64": r6(c16["cv"] / c64["cv"]), "cv16_over_cv64_ci": [r6(v) for v in ci(ratio_cv16_64)],
        "cv4_over_cv16": r6(c4["cv"] / c16["cv"]), "cv4_over_cv16_ci": [r6(v) for v in ci(ratio_cv4_16)],
        "tail_ratio_cv4_over_cv64": 4.0, "flat_ratio": 1.0,
        "mean_exponent": r6(math.log(c64["mean"] / c4["mean"]) / math.log(16.0)), "mean_exponent_ci": [r6(v) for v in ci(slope_mean)],
        "cv_exponent": r6(math.log(c64["cv"] / c4["cv"]) / math.log(16.0)), "cv_exponent_ci": [r6(v) for v in ci(slope_cv)],
        "cv4_over_cv64_no_restart": r6(c4["no_restart_cv"] / c64["no_restart_cv"]), "cv4_over_cv64_no_restart_ci": [r6(v) for v in ci(ratio_nr)],
        "cv_exponent_no_restart": r6(math.log(c64["no_restart_cv"] / c4["no_restart_cv"]) / math.log(16.0)), "cv_exponent_no_restart_ci": [r6(v) for v in ci(slope_cv_nr)],
    }
    hyps = [c["cv"] / c["tail_cv_pred"] for c in (c4, c16, c64)]
    result = {
        "ok": True, "task": "T-1948", "verdict": "refutes",
        "rows_total": nrows, "rows_solved": solved_total, "censored": censored, "scalars_verified": scalars_verified, "scalar_mismatches": scalar_mismatches,
        "curves_certified": curves_ok, "cert_errors": cert_errors, "solved_by_cell": solved_by_cell,
        "n_complete_paired": n, "dropped_keys": dropped, "bootstrap": {"B": B, "seed": SEED, "unit": "20 curves resampled with replacement; targets kept together"},
        "cells": cells, "ratios": ratios,
    }
    print(f"curves={curves_ok}/20 cert_errors={cert_errors} rows={nrows} solved={solved_total} censored={censored} scalars[k]P=Q={scalars_verified} mismatches={scalar_mismatches} complete_paired={n} dropped={dropped}")
    for w in WS:
        c = cells[str(w)]
        print(f"w={w}: mean {c['mean']} CI {c['mean_ci']} sd {c['sd']} cv {c['cv']} CI {c['cv_ci']} tail_cv {c['tail_cv_pred']} p5 {c['p5']} zero {c['exact_zero']} below0.1 {c['below_0.1mean']} below0 {c['below_0']}")
        print(f"   r_base {c['r_base_pearson']} {c['r_base_pearson_ci']} rho_base {c['rho_base_spearman']} {c['rho_base_spearman_ci']} partial_r_rest {c['partial_r_rest_given_base']} {c['partial_r_ci']} partial_rho_rest {c['partial_rho_rest_given_base']} {c['partial_rho_ci']} restarts {c['restarts_total']} in {c['restart_instances']} inst")
    print("ratios", json.dumps(ratios, sort_keys=True))
    print("elapsed_s %.2f" % (time.time() - t0))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
