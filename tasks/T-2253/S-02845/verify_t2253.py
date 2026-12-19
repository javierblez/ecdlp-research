#!/usr/bin/env python3
"""T-2253 stdlib data-only verifier (no peer code executed).
Decodes rows_dataonly_2253.lzma.b85 (six G6 packs, 8,700 rows; J, curve, table,
lag2_16m, lag2_8m, detP, salt, row position), reproduces classes and fixed-gate
confusions, reports curve/residue/row-half strata, fits aggregated binomial
logistic LRTs with pack+J controls for curve/residue/half on deep, detP>=6 and
fixed-gate error, applies BH multiplicity control, computes pack-level >=2x
consistency and stratified bootstrap intervals, and verdicts the negligible-
effects hypothesis. Prints compact JSON (<6 KB), writes results_t2253.json."""
import base64, collections, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
PACKS = ["T-2147", "T-2159", "T-2164", "T-2187", "T-2196", "T-2186"]
SIZES = [1500, 900, 1500, 1200, 1200, 2400]
CLEAN = 3_200_000; DEEP = 32_000_000; MAG = 4_000_000


def sigmoid(z):
    if z >= 0:
        e = math.exp(-z); return 1.0 / (1.0 + e)
    e = math.exp(z); return e / (1.0 + e)


def pct(v, q):
    if not v: return None
    v = sorted(v); h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def median(v): return pct(v, 0.5)
def r4(x): return None if x is None else round(x, 4)


def cint(v):
    v = [x for x in v if x is not None]
    if not v: return [None, None]
    return [round(pct(v, 0.025), 4), round(pct(v, 0.975), 4)]


def gammaincc(a, x):
    if x <= 0: return 1.0
    if x < a + 1.0:
        ap = a; summ = 1.0 / a; delt = summ
        for _ in range(1000):
            ap += 1.0; delt *= x / ap; summ += delt
            if abs(delt) < abs(summ) * 1e-14: break
        P = summ * math.exp(-x + a * math.log(x) - math.lgamma(a))
        return max(0.0, min(1.0, 1.0 - P))
    b = x + 1.0 - a; c = 1e300; d = 1.0 / b; h = d
    for i in range(1, 1000):
        an = -i * (i - a); b += 2.0
        d = an * d + b
        if abs(d) < 1e-300: d = 1e-300
        c = b + an / c
        if abs(c) < 1e-300: c = 1e-300
        d = 1.0 / d; delt = d * c; h *= delt
        if abs(delt - 1.0) < 1e-14: break
    return math.exp(-x + a * math.log(x) - math.lgamma(a)) * h


def invert(A):
    n = len(A)
    aug = [A[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-15: raise ValueError("singular")
        if piv != col: aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]; aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col:
                f = aug[r][col]
                if f:
                    rr = aug[r]; rc = aug[col]
                    for j in range(2 * n): rr[j] -= f * rc[j]
    return [row[n:] for row in aug]


def _fit_logit(cells, use_cat, ridge=1e-8, maxiter=120):
    """Fit aggregated binomial logistic with sparse design.
    cells: (pack_idx, J, cat, N, K). Controls: intercept + pack dummies (5) +
    J dummies (len(js)-1); optional cat dummies. Backtracking Newton on the
    lightly ridge-penalized log-likelihood. Robust when a few cells have K=0."""
    js = sorted(set(c[1] for c in cells))
    cats = sorted(set(c[2] for c in cells)) if use_cat else []
    n_j = len(js) - 1
    n_cat = len(cats) - 1 if use_cat else 0
    p = 1 + len(PACKS) - 1 + n_j + n_cat
    jpos = {j: 1 + len(PACKS) - 1 + i for i, j in enumerate(js[1:])}
    cbase = 1 + len(PACKS) - 1 + n_j
    cpos = {c: cbase + i for i, c in enumerate(cats[1:])} if use_cat else {}
    sparse = []
    for pack_i, J, cat, N, K in cells:
        idx = [0]
        if pack_i: idx.append(pack_i)
        if J in jpos: idx.append(jpos[J])
        if use_cat and cat in cpos: idx.append(cpos[cat])
        sparse.append((idx, N, K))

    def obj(b):
        ll = 0.0
        for idx, N, K in sparse:
            eta = 0.0
            for i in idx: eta += b[i]
            if eta >= 0.0:
                e = math.exp(-eta); lp = -math.log1p(e); l1p = -eta - math.log1p(e)
            else:
                e = math.exp(eta); lp = eta - math.log1p(e); l1p = -math.log1p(e)
            ll += K * lp + (N - K) * l1p
        return ll - 0.5 * ridge * sum(x * x for x in b)

    beta = [0.0] * p
    ll = obj(beta); it = 0
    for it in range(maxiter):
        g = [0.0] * p; H = [[0.0] * p for _ in range(p)]
        for idx, N, K in sparse:
            eta = 0.0
            for i in idx: eta += beta[i]
            prob = sigmoid(eta)
            w = max(N * prob * (1.0 - prob), 1e-12)
            d = K - N * prob
            L = len(idx)
            for a in range(L):
                ia = idx[a]; g[ia] += d
                for b in range(a, L):
                    H[ia][idx[b]] += w
        for a in range(p):
            g[a] -= ridge * beta[a]; H[a][a] += ridge
            for b in range(a + 1, p): H[b][a] = H[a][b]
        try:
            inv = invert(H)
        except ValueError:
            break
        step = [sum(inv[i][j] * g[j] for j in range(p)) for i in range(p)]
        gd = sum(g[i] * step[i] for i in range(p))
        if gd <= 0.0: break
        alpha = 1.0; accepted = False
        for _ls in range(50):
            nb = [beta[i] + alpha * step[i] for i in range(p)]
            nll = obj(nb)
            if nll >= ll + 1e-4 * alpha * gd:
                beta = nb; ll = nll; accepted = True; break
            alpha *= 0.5
        if not accepted: break
        if max(abs(alpha * step[i]) for i in range(p)) < 1e-9: break
    return ll, p, it + 1


def logistic_lrt(rows, dim, outcome):
    # Drop J levels with zero events globally for this outcome: such categories
    # produce quasi-complete separation in pack+J fixed-effect logistic models.
    ev = collections.Counter(); allj = set()
    for r in rows:
        allj.add(r["J"])
        if r[outcome]: ev[r["J"]] += 1
    keep_j = {j for j in allj if ev[j] > 0}; dropped_j = sorted(allj - keep_j)
    used = [r for r in rows if r["J"] in keep_j]
    assert len(used) > 0 and len(keep_j) >= 2
    agg = collections.defaultdict(lambda: [0, 0])
    for r in used:
        key = (PACKS.index(r["pack"]), r["J"], r[dim])
        agg[key][0] += 1; agg[key][1] += r[outcome]
    cells = [(k[0], k[1], k[2], v[0], v[1]) for k, v in sorted(agg.items())]
    ll0, p0, it0 = _fit_logit(cells, False)
    ll1, p1, it1 = _fit_logit(cells, True)
    df = p1 - p0
    LRT = max(0.0, 2.0 * (ll1 - ll0))
    pval = gammaincc(df / 2.0, LRT / 2.0)
    return {"outcome": outcome, "dimension": dim, "cells": len(cells), "rows_used": len(used),
            "dropped_zero_event_J": dropped_j, "LRT": r4(LRT), "df": df,
            "p": float("%.4g" % pval), "ll_null": r4(ll0), "ll_full": r4(ll1),
            "iter_null": it0, "iter_full": it1}


def pearson_chi2(rows, dim, outcome):
    counts = collections.defaultdict(lambda: [0, 0])
    for r in rows:
        c = r[dim]; counts[c][0] += 1; counts[c][1] += r[outcome]
    N = sum(v[0] for v in counts.values()); K = sum(v[1] for v in counts.values())
    phat = K / N; chi = 0.0
    for n, k in counts.values():
        e1 = n * phat; e0 = n * (1 - phat)
        if e1 > 0: chi += (k - e1) ** 2 / e1
        if e0 > 0: chi += ((n - k) - e0) ** 2 / e0
    df = len(counts) - 1
    return {"chi2": r4(chi), "df": df, "p": float("%.4g" % gammaincc(df / 2.0, chi / 2.0))}


def boot_max_frac(rows, dim, outcome="deep", B=1000, seed=20261219):
    cats = sorted(set(r[dim] for r in rows))
    cidx = {c: i for i, c in enumerate(cats)}
    strata = collections.defaultdict(list)
    for r in rows:
        strata[(r["pack"], r["J"])].append((cidx[r[dim]], r[outcome]))
    arrs = list(strata.values()); rng = random.Random(seed)
    maxs = []; mins = []
    for _ in range(B):
        Nc = [0] * len(cats); Kc = [0] * len(cats)
        for arr in arrs:
            n = len(arr)
            for _k in range(n):
                ci, y = arr[rng.randrange(n)]
                Nc[ci] += 1; Kc[ci] += y
        fr = [Kc[i] / Nc[i] for i in range(len(cats)) if Nc[i] > 0]
        maxs.append(max(fr)); mins.append(min(fr))
    return {"max_fraction_ci": cint(maxs), "min_fraction_ci": cint(mins),
            "observed_max_fraction": r4(max(sum(r[outcome] for r in rows if r[dim] == c) / sum(1 for r in rows if r[dim] == c) for c in cats)),
            "observed_min_fraction": r4(min(sum(r[outcome] for r in rows if r[dim] == c) / sum(1 for r in rows if r[dim] == c) for c in cats))}


def main():
    prov = json.load(open(os.path.join(HERE, "provenance_t2253.json"), encoding="ascii"))
    assert prov["task"] == "T-2253" and prov["rows"] == 8700 and prov["magic"] == "T2253DO1"
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_dataonly_2253.lzma.b85"), "rb").read()))
    mg, nr = struct.unpack_from("<8sQ", raw, 0); assert mg == b"T2253DO1" and nr == 8700
    rows = []; pos = 16; pack_rows = collections.Counter()
    for _ in range(8700):
        pc, rp, J, cv, tb, l16, l8, det, sc = struct.unpack_from("<BHHBHIIBB", raw, pos); pos += 18
        assert 0 <= pc < len(PACKS) and rp < SIZES[pc] and cv < 20 and 0 < tb < 65536
        prod = J * l16; deep = 1 if prod > DEEP else 0
        gate = 1 if (det >= 6 and l16 >= MAG) else 0
        err = 1 if ((deep and not gate) or ((not deep) and gate)) else 0
        r = {"pack": PACKS[pc], "row_pos": rp, "J": J, "curve": cv, "table": tb, "res": tb % 5,
             "l16": l16, "l8": l8, "det": det, "salt": sc, "prod": prod, "cls": "deep" if deep else ("clean" if prod <= CLEAN else "mild"),
             "deep": deep, "det6": 1 if det >= 6 else 0, "gate": gate, "fn": 1 if deep and not gate else 0,
             "fp": 1 if (not deep) and gate else 0, "err": err, "half": 0 if rp < SIZES[pc] // 2 else 1}
        rows.append(r); pack_rows[r["pack"]] += 1
    assert pos == len(raw) and len(rows) == 8700
    per_pack = {p: len([r for r in rows if r["pack"] == p]) for p in PACKS}
    assert per_pack == dict(zip(PACKS, SIZES))
    for pp in prov["packs"]:
        rp_pack = [r for r in rows if r["pack"] == pp["pack"]]
        assert len(rp_pack) == pp["rows"]
        assert sorted(set(r["J"] for r in rp_pack)) == pp["J"]
        assert set(r["curve"] for r in rp_pack) == set(range(20))
        assert sorted(set(r["res"] for r in rp_pack)) == pp["table_residues"] == [0, 1, 2, 3, 4]
        assert all(r["table"] > 0 for r in rp_pack)
    assert sum(r["deep"] for r in rows) == 850 and sum(r["det6"] for r in rows) == 1186
    tp = sum(1 for r in rows if r["deep"] and r["gate"]); fn = sum(r["fn"] for r in rows); fp = sum(r["fp"] for r in rows)
    tn = sum(1 for r in rows if (not r["deep"]) and (not r["gate"]))
    assert (tp, fn, fp, tn) == (734, 116, 0, 7850)
    # pack/J totals
    by_pack = {}
    for p in PACKS:
        rs = [r for r in rows if r["pack"] == p]
        by_pack[p] = {"rows": len(rs), "J": sorted(set(r["J"] for r in rs)), "deep": sum(r["deep"] for r in rs),
                      "det6": sum(r["det6"] for r in rs), "FN": sum(r["fn"] for r in rs), "FP": sum(r["fp"] for r in rs)}
        assert by_pack[p]["deep"] == sum(r["deep"] for r in rs)
    # strata statistics
    def strata(dim, cats):
        out = {}
        for c in cats:
            rs = [r for r in rows if r[dim] == c]
            lpv = [math.log(r["prod"]) for r in rs if r["prod"] > 0]
            out[str(c)] = {"n": len(rs), "deep": sum(r["deep"] for r in rs), "deep_frac": r4(sum(r["deep"] for r in rs) / len(rs)),
                           "det6_rate": r4(sum(r["det6"] for r in rs) / len(rs)),
                           "median_log_prod": r4(median(lpv)), "FN": sum(r["fn"] for r in rs), "FP": sum(r["fp"] for r in rs),
                           "err": sum(r["err"] for r in rs)}
        return out
    curve_stats = strata("curve", list(range(20)))
    residue_stats = strata("res", list(range(5)))
    half_stats = strata("half", [0, 1])
    # chi-square pooled
    chi_tbl = {}
    for outcome in ("deep", "det6", "err"):
        for dim in ("curve", "res", "half"):
            chi_tbl[outcome + "_" + dim] = pearson_chi2(rows, dim, outcome)
    # logistic LRT with pack+J controls and BH
    tests = []
    for outcome in ("deep", "det6", "err"):
        for dim in ("curve", "res", "half"):
            tests.append(logistic_lrt(rows, dim, outcome))
    m = len(tests); order = sorted(range(m), key=lambda i: tests[i]["p"]); q = [0.0] * m; prev = 1.0
    for rank in range(m - 1, -1, -1):
        i = order[rank]; val = min(prev, tests[i]["p"] * m / (rank + 1)); prev = val; q[i] = val
    for t, qv in zip(tests, q): t["q_BH"] = float("%.4g" % qv)
    min_q = min(q); any_sig = any(qv < 0.05 for qv in q)
    # consistent >=2x across >=4 packs
    def consistency(outcome):
        res = {}
        for dim, cats in [("curve", list(range(20))), ("res", list(range(5))), ("half", [0, 1])]:
            top = ("", -1, [])
            for c in cats:
                n2 = 0; details = []
                for p in PACKS:
                    rs = [r for r in rows if r["pack"] == p and r[dim] == c]
                    if not rs: continue
                    exp = 0.0
                    for J in sorted(set(r["J"] for r in rs)):
                        base = [r for r in rows if r["pack"] == p and r["J"] == J]
                        frac = sum(r[outcome] for r in base) / len(base)
                        exp += frac * sum(1 for r in rs if r["J"] == J)
                    obs = sum(r[outcome] for r in rs)
                    ratio = obs / exp if exp > 0 else None
                    if ratio is not None and ratio >= 2.0: n2 += 1
                    details.append([p, obs, r4(exp), r4(ratio) if ratio is not None else None])
                if n2 > top[1]: top = (str(c), n2, details)
            res[dim] = {"max_packs_ge_2x": top[1], "stratum": top[0], "details": top[2]}
        return res
    cons = {"deep": consistency("deep"), "err": consistency("err")}
    max_n2 = max(v["max_packs_ge_2x"] for out in cons.values() for v in out.values())
    assert max_n2 == 3 and cons["err"]["curve"]["max_packs_ge_2x"] == 3
    # bootstrap intervals
    boot_curve_deep = boot_max_frac(rows, "curve", "deep", 1000)
    boot_res_deep = boot_max_frac(rows, "res", "deep", 1000)
    # verdict: refuted iff consistent >=2x in >=4 packs or significant residual variance beyond J/pack after BH
    refuted = (max_n2 >= 4) or any_sig
    outcome = "negative" if refuted else "completed"
    summary = {
        "ok": True, "task": "T-2253", "rows": 8700, "deep": 850, "det6": 1186,
        "fixed_gate": {"TP": tp, "FN": fn, "FP": fp, "TN": tn, "precision": 1.0, "recall": r4(tp / (tp + fn))},
        "per_pack": by_pack,
        "curve_stats": curve_stats,
        "residue_stats": residue_stats, "half_stats": half_stats,
        "curve_deep_frac_range": [min(v["deep_frac"] for v in curve_stats.values()), max(v["deep_frac"] for v in curve_stats.values())],
        "curve_best": max(curve_stats.items(), key=lambda kv: kv[1]["deep_frac"])[0],
        "curve_worst": min(curve_stats.items(), key=lambda kv: kv[1]["deep_frac"])[0],
        "chi2_pooled": {k: v["p"] for k, v in chi_tbl.items()},
        "logistic_LRT_packJ_controls": [{"test": t["outcome"] + "_" + t["dimension"], "LRT": t["LRT"], "df": t["df"], "p": t["p"], "q_BH": t["q_BH"], "dropped_zero_event_J": t["dropped_zero_event_J"]} for t in tests],
        "min_BH_q": float("%.4g" % min_q), "any_significant_after_BH": any_sig,
        "consistency_2x": {"deep_curve_max_packs": cons["deep"]["curve"]["max_packs_ge_2x"],
                           "deep_res_max_packs": cons["deep"]["res"]["max_packs_ge_2x"],
                           "deep_half_max_packs": cons["deep"]["half"]["max_packs_ge_2x"],
                           "err_curve_max_packs": cons["err"]["curve"]["max_packs_ge_2x"],
                           "err_curve_stratum": cons["err"]["curve"]["stratum"],
                           "err_res_max_packs": cons["err"]["res"]["max_packs_ge_2x"],
                           "err_half_max_packs": cons["err"]["half"]["max_packs_ge_2x"],
                           "max_packs_ge_2x": max_n2, "threshold_packs": 4},
        "bootstrap": {"max_curve_deep_frac": boot_curve_deep, "max_residue_deep_frac": boot_res_deep},
        "verdict": {"outcome": outcome, "negligible_effects_supported": not refuted, "refuted": refuted,
                    "reason": "no consistent >=2x curve/residue/half effect across >=4 packs (max 3, curve8 gate errors only) and no logistic residual variance beyond pack+J controls after BH (min q=%.4g); negligible-effects hypothesis stands" % min_q},
    }
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)
    full = {
        "task": "T-2253", "dataonly": True, "provenance": prov,
        "totals": {"rows": 8700, "deep": 850, "det6": 1186, "fixed_gate": summary["fixed_gate"], "per_pack": by_pack},
        "strata": {"curve": curve_stats, "residue": residue_stats, "half": half_stats},
        "chi2_pooled": chi_tbl, "logistic_LRT": tests, "BH_min_q": min_q, "any_sig_BH": any_sig,
        "consistency": cons, "consistency_max_n2": max_n2,
        "bootstrap": summary["bootstrap"], "summary": summary,
    }
    json.dump(full, open(os.path.join(HERE, "results_t2253.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
