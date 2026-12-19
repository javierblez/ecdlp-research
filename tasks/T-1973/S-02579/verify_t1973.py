#!/usr/bin/env python3
"""Deterministic stdlib verifier for T-1973 (R49.1).
Reads curves_t1973.json, rows_t1973.b64 (400 paired rows in 10 cells) and
s02508_600.b64 (the 600 S-02508 rows used for pooled per-b inference).
Re-certifies all 16 curves, checks target weights and fresh-target rule,
re-checks every submitted [k]P=Q certificate with its own arithmetic and every
reused row against S-02508, re-runs the early-exit MITM for all 200 new rows,
recomputes m_full closed form for all rows, cell and pooled quantiles, crossings
w*, kappas, H1 two-sample KS, H2/H3 1000-resample curve-cluster bootstraps, and
prints a final ECDLP_RESULT_JSON line matching reproduce.expected.
"""
import json, base64, zlib, math, random, time
from math import comb

MASK = (1 << 64) - 1
GOLD = 0x9E3779B97F4A7C15
SEED_BOOT = 1973
NB = 1000
S02522_WSTAR = {40: 6.98, 48: 8.65}
H3_THRESH = {40: 100.0, 48: 500.0}

# ---------- target generation for the five new cells (same rule as prep_t1973.py) ----------
def sm64(x):
    x = (x + GOLD) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)

def target_new(b, ci, w, inst, r, used):
    attempt = 0
    while True:
        seed = (1973 * 1000003 + b * 7919 + ci * 131071 + w * 1009 + inst * 101 + attempt * 1000003) & MASK
        t = 0; n = 0; cnt = 0
        while cnt < w:
            pos = sm64((seed + t * GOLD) & MASK) % b
            t += 1
            if not ((n >> pos) & 1):
                n |= 1 << pos; cnt += 1
        if n != 0 and n < r and n.bit_count() == w and n not in used:
            return n
        attempt += 1

# ---------- elliptic curve arithmetic ----------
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

# ---------- MITM counter (fresh Python implementation of the stated Gray-code accounting) ----------
MASKS = {}
def gen_masks(n, t):
    key = (n, t)
    if key in MASKS: return MASKS[key]
    if t == 0: out = [0]
    elif t == n: out = [(1 << n) - 1]
    else:
        a = gen_masks(n - 1, t); b = gen_masks(n - 1, t - 1)
        out = a + [m | (1 << (n - 1)) for m in reversed(b)]
    MASKS[key] = out
    return out

SPLITS = {}
def splits(b, w):
    key = (b, w)
    if key in SPLITS: return SPLITS[key]
    hL = b // 2; hH = b - hL
    sp = []
    for wl in range(w + 1):
        wh = w - wl
        if wl > hL or wh > hH: continue
        cl = comb(hL, wl); ch = comb(hH, wh)
        (CT, wt, CE, we) = (cl, wl, ch, wh) if cl <= ch else (ch, wh, cl, wl)
        f = wt + 2 * (CT - 1) + we
        sp.append((wl, cl * ch, f, f + 2 * (CE - 1)))
    sp.sort(key=lambda s: (-s[1], s[0]))
    SPLITS[key] = sp
    return sp

def m_full_formula(b, w):
    return (b - 1) + sum(s[3] for s in splits(b, w))

def run_mitm_py(c, n, w):
    p = c["p"]; r = c["r"]; P = (c["P"][0], c["P"][1])
    b = r.bit_length(); hL = b // 2; hH = b - hL
    pre = b - 1
    PW = [P]
    for _ in range(1, b): PW.append(ec_add(PW[-1], PW[-1], p))
    NPW = [None if a is None else (a[0], (-a[1]) % p) for a in PW]
    Q = ec_mul(n, P, p)
    sp = splits(b, w)
    accumulated = pre
    peak = 0; tried = 0
    found_raw = None; adds_result = None
    for s in sp:
        wl = s[0]; wh = w - wl; cl = comb(hL, wl); ch = comb(hH, wh)
        if cl <= ch: bt, mt, wt, be, me, we = 0, hL, wl, hL, hH, wh
        else: bt, mt, wt, be, me, we = hL, hH, wh, 0, hL, wl
        CT = comb(mt, wt); CE = comb(me, we)
        if CT > peak: peak = CT
        tried += 1
        mt_masks = gen_masks(mt, wt)
        table = {}
        prev = 0; S = None
        # build table in Gray order
        for idx, mask in enumerate(mt_masks):
            if idx == 0:
                S = None
                for j in range(mt):
                    if (mask >> j) & 1: S = ec_add(S, PW[bt + j], p)
            else:
                d = mask ^ prev; rem = d & prev; add = d & mask
                S = ec_add(S, NPW[bt + ((rem & -rem).bit_length() - 1)], p)
                S = ec_add(S, PW[bt + ((add & -add).bit_length() - 1)], p)
            prev = mask
            table[S] = mask
        me_masks = gen_masks(me, we)
        Rp = Q; prev = 0; hit = None; hit_idx = -1
        for idx, mask in enumerate(me_masks):
            if idx == 0:
                Rp = Q
                for j in range(me):
                    if (mask >> j) & 1: Rp = ec_add(Rp, NPW[be + j], p)
            else:
                d = mask ^ prev; rem = d & prev; add = d & mask
                Rp = ec_add(Rp, PW[be + ((rem & -rem).bit_length() - 1)], p)
                Rp = ec_add(Rp, NPW[be + ((add & -add).bit_length() - 1)], p)
            prev = mask
            if Rp in table:
                hit = (table[Rp], mask); hit_idx = idx; break
        table_ops = wt + 2 * (CT - 1)
        enum_ops = we + 2 * hit_idx if hit_idx >= 0 else 0
        adds_result = accumulated + table_ops + enum_ops
        if hit is not None:
            tmask, emask = hit
            nT = 0; nE = 0
            for j in range(mt):
                if (tmask >> j) & 1: nT |= 1 << (bt + j)
            for j in range(me):
                if (emask >> j) & 1: nE |= 1 << (be + j)
            found_raw = nT + nE
            break
        accumulated += table_ops + we + 2 * (CE - 1)
    mfull = m_full_formula(b, w)
    chkpt = ec_mul(found_raw % r, P, p) if found_raw is not None else None
    m_ok = 1 if (found_raw is not None and chkpt == Q) else 0
    m_exact = 1 if (found_raw == n) else 0
    return {"m_adds": adds_result, "m_peak": peak, "m_tried": tried, "m_full": mfull, "m_true": found_raw, "m_pre": pre, "m_ok": m_ok, "m_exact": m_exact, "m_nfound": found_raw}

# ---------- statistics ----------
def mean(xs): return sum(xs) / len(xs)
def quantile_sorted(ys, q):
    n = len(ys); x = min(max((n - 1) * q, 0.0), n - 1); lo = int(math.floor(x)); hi = min(n - 1, lo + 1)
    return ys[lo] if hi == lo else ys[lo] * (hi - x) + ys[hi] * (x - lo)
def quantile(xs, q): return quantile_sorted(sorted(xs), q)
def lc(b, w): return math.lgamma(b + 1) - math.lgamma(w + 1) - math.lgamma(b - w + 1)
def cross_full(T, b):
    # m_full(b,w) strictly increasing in w; log-linear interpolation between adjacent even w (start w=2)
    prev = None; w = 2
    while w <= b:
        v = m_full_formula(b, w)
        if v >= T:
            if prev is None: return float(w), (w, w)
            w0, v0 = prev
            return w0 + (w - w0) * math.log(T / v0) / math.log(v / v0), (w0, w)
        prev = (w, v); w += 2
    return None, None
def cross_avg(cell_means, b):
    # cell_means: dict w -> (mean_m_adds, mean_g6)
    prev = None
    for w in sorted(cell_means):
        ma, mg = cell_means[w]
        rr = ma / mg
        if rr >= 1:
            if prev is None: return float(w), (w, w)
            w0, r0 = prev
            return w0 + (w - w0) * math.log(r0) / (math.log(r0) - math.log(rr)), (w0, w)
        prev = (w, rr)
    return None, None
def ks_2samp_p(a, b):
    # two-sided two-sample KS with asymptotic Kolmogorov survival (Numerical Recipes form)
    sa = sorted(a); sb = sorted(b); n1 = len(sa); n2 = len(sb)
    i = j = 0; d = 0.0
    while i < n1 or j < n2:
        if j >= n2 or (i < n1 and sa[i] < sb[j]): x = sa[i]
        elif i >= n1 or sb[j] < sa[i]: x = sb[j]
        else: x = sa[i]
        while i < n1 and sa[i] == x: i += 1
        while j < n2 and sb[j] == x: j += 1
        d = max(d, abs(i / n1 - j / n2))
    en = math.sqrt(n1 * n2 / (n1 + n2))
    lam = (en + 0.12 + 0.11 / en) * d
    if lam <= 0: p = 1.0
    else:
        s = 0.0
        for k in range(1, 100):
            term = 2.0 * (1.0 if k % 2 == 1 else -1.0) * math.exp(-2.0 * k * k * lam * lam)
            s += term
            if abs(term) < 1e-12: break
        p = max(0.0, min(1.0, s))
    return d, p

def ci_percentile(vals):
    v = sorted(vals); n = len(v)
    return [v[int(0.025 * (n - 1))], v[int(0.975 * (n - 1))]]

def main():
    t0 = time.time()
    curves_by_b = json.load(open("curves_t1973.json", encoding="utf-8"))
    C = {int(b): curves_by_b[b] for b in ("40", "48")}
    # decode paired rows
    obj = json.loads(zlib.decompress(base64.b64decode(open("rows_t1973.b64", "rb").read())))
    cols = obj["columns"]; arr = obj["cols"]; nrows = len(arr[0])
    paired = [{cols[k]: arr[k][i] for k in range(len(cols))} for i in range(nrows)]
    # decode all S-02508 rows
    o2 = json.loads(zlib.decompress(base64.b64decode(open("s02508_600.b64", "rb").read())))
    c2 = o2["columns"]; a2 = o2["cols"]
    srows = [{c2[k]: a2[k][i] for k in range(len(c2))} for i in range(len(a2[0]))]
    s_by_key = {(r["b"], r["w"], r["curve"], r["inst"]): r for r in srows}
    # ---------- curve certification ----------
    cert_ok = 0; cert_err = 0
    for b in (40, 48):
        for c in C[b]:
            p, bc, r = c["p"], c["b"], c["r"]; P = (c["P"][0], c["P"][1])
            checks = [is_prime(p), is_prime(r), p % 3 == 1, (P[1] * P[1] - P[0] ** 3 - bc) % p == 0,
                      ec_mul(r, P, p) is None, pow(c["beta"], 3, p) == 1 and c["beta"] != 1,
                      (c["beta"] * c["beta"] + c["beta"] + 1) % p == 0,
                      (c["lam"] * c["lam"] + c["lam"] + 1) % r == 0 and c["lam"] != 1,
                      ec_mul(c["lam"], P, p) == ((c["beta"] * P[0]) % p, P[1])]
            if all(checks): cert_ok += 1
            else: cert_err += 1
    # ---------- paired row structure and certificates ----------
    assert nrows == 400
    cells_paired = {}
    for r in paired: cells_paired.setdefault((r["b"], r["w"]), []).append(r)
    assert len(cells_paired) == 10 and all(len(v) == 40 for v in cells_paired.values())
    new_cells = {(40, 2), (40, 4), (40, 6), (48, 4), (48, 6)}
    reused_cells = {(40, 8), (40, 10), (48, 8), (48, 10), (48, 12)}
    # target rule for new rows and weight checks all rows
    target_err = 0
    new_used = {key: set() for key in new_cells}
    for key in sorted(new_cells):
        b, w = key
        for ci in range(8):
            rcurve = C[b][ci]["r"]
            for inst in range(5):
                rr = [x for x in cells_paired[key] if x["curve"] == ci and x["inst"] == inst]
                assert len(rr) == 1
                n_exp = target_new(b, ci, w, inst, rcurve, new_used[key])
                if rr[0]["n"] != n_exp: target_err += 1
                new_used[key].add(n_exp)
    weight_err = 0
    for r in paired:
        if not (0 < r["n"] < C[r["b"]][r["curve"]]["r"] and r["n"].bit_count() == r["w"]): weight_err += 1
    # reused-row provenance vs S-02508
    reused_mismatch = 0
    for r in paired:
        if r["source_new"] == 0:
            o = s_by_key.get((r["b"], r["w"], r["curve"], r["inst"]))
            if o is None: reused_mismatch += 1; continue
            for k in ("n", "g_walk", "g_ops", "g_ok", "m_adds", "m_peak", "m_tried", "m_full", "m_ok", "m_exact"):
                if r[k] != o[k]: reused_mismatch += 1
        else:
            assert (r["b"], r["w"]) in new_cells
    # every [k]P=Q certificate for paired rows: k_g6 and m_nfound
    cert_g6_ok = 0; cert_mitm_ok = 0; cert_bad = 0
    for r in paired:
        c = C[r["b"]][r["curve"]]; p = c["p"]; r_ord = c["r"]; P = (c["P"][0], c["P"][1])
        Q = ec_mul(r["n"], P, p)
        k1 = r["k_g6"] % r_ord
        if k1 == r["n"] % r_ord and ec_mul(k1, P, p) == Q: cert_g6_ok += 1
        else: cert_bad += 1
        k2 = (r["m_nfound"] or 0) % r_ord
        if k2 == r["n"] % r_ord and ec_mul(k2, P, p) == Q: cert_mitm_ok += 1
        else: cert_bad += 1
    # m_full closed form for all rows (paired + S-02508)
    mfull_err = 0
    for r in paired:
        if r["m_full"] != m_full_formula(r["b"], r["w"]): mfull_err += 1
    for r in srows:
        if r["m_full"] != m_full_formula(r["b"], r["w"]): mfull_err += 1
    s_ok = sum(1 for r in srows if r["g_ok"] == 1 and r["m_ok"] == 1 and r["n"].bit_count() == r["w"])
    # ---------- re-run MITM on all 200 new rows ----------
    mitm_mismatch = 0; mitm_checked = 0; mitm_new_ok = 0
    for r in paired:
        if r["source_new"] == 1:
            c = C[r["b"]][r["curve"]]
            o = run_mitm_py(c, r["n"], r["w"])
            mitm_checked += 1
            good = all(o[k] == r[k] for k in ("m_adds", "m_peak", "m_tried", "m_full", "m_pre", "m_ok", "m_exact")) and (r["m_nfound"] % c["r"]) == (o["m_nfound"] % c["r"])
            if good: mitm_new_ok += 1
            else:
                mitm_mismatch += 1
                if mitm_mismatch <= 3: print("MITM MISMATCH", r["b"], r["w"], r["curve"], r["inst"], o, {k: r[k] for k in ("m_adds", "m_peak", "m_tried", "m_full", "m_pre", "m_ok", "m_exact")})
    # ---------- per-cell table (paired 400 rows) ----------
    cell_out = {}
    for (b, w), rs in sorted(cells_paired.items()):
        g6 = [r["g_walk"] + r["g_ops"] for r in rs]
        mm = [r["m_adds"] for r in rs]
        sg = sorted(g6)
        cell_out[f"{b}_{w}"] = {
            "b": b, "w": w, "n": len(rs), "source": "new_T1973" if (b, w) in new_cells else "S-02508_reused",
            "mean_g6": round(mean(g6), 2), "mean_mitm_adds": round(mean(mm), 2), "m_full": m_full_formula(b, w),
            "mean_g6_arr": g6, "mean_mitm_arr": mm,
            "q95_g6_descriptive": round(quantile_sorted(sg, 0.95), 2), "q99_g6_descriptive": round(quantile_sorted(sg, 0.99), 2),
            "peak_m_peak_max": max(r["m_peak"] for r in rs),
        }
    # ---------- pooled per-b dataset: all 600 S-02508 rows + 200 new rows ----------
    pooled = {40: [], 48: []}
    for r in srows:
        pooled[r["b"]].append({"curve": r["curve"], "w": r["w"], "g6": r["g_walk"] + r["g_ops"], "m_adds": r["m_adds"], "source": "S-02508"})
    for r in paired:
        if r["source_new"] == 1:
            pooled[r["b"]].append({"curve": r["curve"], "w": r["w"], "g6": r["g_walk"] + r["g_ops"], "m_adds": r["m_adds"], "source": "new"})
    pooled_summary = {}
    for b in (40, 48):
        rowsb = pooled[b]
        rb_bar = mean([c["r"] for c in C[b]])
        g_sorted = sorted(r["g6"] for r in rowsb)
        targets = {"mean": mean([r["g6"] for r in rowsb]), "median": quantile_sorted(g_sorted, 0.5), "q75": quantile_sorted(g_sorted, 0.75),
                   "q90": quantile_sorted(g_sorted, 0.90), "q95": quantile_sorted(g_sorted, 0.95), "q99": quantile_sorted(g_sorted, 0.99), "max": g_sorted[-1]}
        tgt_out = {}
        for nm, T in targets.items():
            ws, bracket = cross_full(T, b)
            tgt_out[nm] = {"T": round(T, 2), "wstar": round(ws, 4), "bracket": list(bracket), "kappa": float("%.4g" % (math.exp(lc(b, ws)) / rb_bar))}
        # average-case crossing from cell means (all pooled rows)
        cm = {}
        for w in sorted(set(r["w"] for r in rowsb)):
            rs = [r for r in rowsb if r["w"] == w]
            cm[w] = (mean([r["m_adds"] for r in rs]), mean([r["g6"] for r in rs]))
        wa, abr = cross_avg(cm, b)
        pooled_summary[str(b)] = {"n": len(rowsb), "n_s02508": sum(1 for r in rowsb if r["source"] == "S-02508"), "n_new": sum(1 for r in rowsb if r["source"] == "new"),
                                    "targets": tgt_out, "wstar_avg": round(wa, 4), "avg_bracket": list(abr), "kappa_avg": float("%.4g" % (math.exp(lc(b, wa)) / rb_bar)), "r_bar": rb_bar}
        pooled_summary[str(b)]["kappa_ratio_avg_over_fullmean"] = round(math.exp(lc(b, wa) - lc(b, tgt_out["mean"]["wstar"])), 2)
    # ---------- H1: two-sample KS new small-w vs S-02508 pooled per b ----------
    H1 = {}
    for b in (40, 48):
        new_g = [r["g6"] for r in pooled[b] if r["source"] == "new"]
        old_g = [r["g6"] for r in pooled[b] if r["source"] == "S-02508"]
        D, p = ks_2samp_p(new_g, old_g)
        H1[str(b)] = {"D": round(D, 5), "p": round(p, 5), "new_n": len(new_g), "old_n": len(old_g), "new_mean": round(mean(new_g), 1), "old_mean": round(mean(old_g), 1), "pass_p_ge_0.05": bool(p >= 0.05)}
    H1["accept"] = bool(H1["40"]["pass_p_ge_0.05"] and H1["48"]["pass_p_ge_0.05"])
    # ---------- curve-cluster bootstrap (8 curves per b, all rows of a resampled curve kept) ----------
    boot = {b: {"wfull": [], "wavg": [], "ratio": [], "q95": [], "q99": []} for b in (40, 48)}
    for b in (40, 48):
        rowsb = pooled[b]
        by_curve = [[] for _ in range(8)]
        for r in rowsb: by_curve[r["curve"]].append(r)
        rng = random.Random(SEED_BOOT + b)
        for rep in range(NB):
            pick = [rng.randrange(8) for _ in range(8)]
            samp = []
            for c in pick: samp.extend(by_curve[c])
            T = mean([r["g6"] for r in samp])
            wf, _ = cross_full(T, b)
            # avg crossing on resampled cell means
            cm = {}
            for r in samp:
                wkey = r["w"]
                if wkey not in cm: cm[wkey] = [0.0, 0.0, 0]
                cm[wkey][0] += r["m_adds"]; cm[wkey][1] += r["g6"]; cm[wkey][2] += 1
            cmean = {w: (v[0] / v[2], v[1] / v[2]) for w, v in cm.items()}
            wa, _ = cross_avg(cmean, b)
            if wf is not None and wa is not None:
                ratio = math.exp(lc(b, wa) - lc(b, wf))
                boot[b]["wfull"].append(wf); boot[b]["wavg"].append(wa); boot[b]["ratio"].append(ratio)
            gs = sorted(r["g6"] for r in samp)
            boot[b]["q95"].append(quantile_sorted(gs, 0.95)); boot[b]["q99"].append(quantile_sorted(gs, 0.99))
    H2 = {}; H3 = {}
    for b in (40, 48):
        wf_point = pooled_summary[str(b)]["targets"]["mean"]["wstar"]
        bracket = pooled_summary[str(b)]["targets"]["mean"]["bracket"]
        wf_ci = [round(v, 4) for v in ci_percentile(boot[b]["wfull"])]
        contains = bool(wf_ci[0] <= S02522_WSTAR[b] <= wf_ci[1])
        # bracketed: crossing lies between two adjacent observed even weights of the pooled grid
        observed = sorted(set(r["w"] for r in pooled[b]))
        bracketed = bool(bracket[0] in observed and bracket[1] in observed and bracket[0] < wf_point < bracket[1])
        new_endpoint = bool((bracket[0] in new_cells_w(b) if False else bracket[0] in {w for (bb, w) in new_cells if bb == b}) or (bracket[1] in {w for (bb, w) in new_cells if bb == b}))
        H2[str(b)] = {"wstar_full": round(wf_point, 4), "wstar_full_ci": wf_ci, "s02522": S02522_WSTAR[b], "contains_s02522": contains,
                      "bracket": list(bracket), "bracketed_by_observed_cells": bracketed, "new_cell_endpoint": new_endpoint, "observed_weights": observed,
                      "q95_ci": [round(v, 1) for v in ci_percentile(boot[b]["q95"])], "q99_ci": [round(v, 1) for v in ci_percentile(boot[b]["q99"])]}
        H2[str(b)]["pass"] = bool(contains and bracketed)
    H2["accept"] = bool(H2["40"]["pass"] and H2["48"]["pass"])
    for b in (40, 48):
        ratio = pooled_summary[str(b)]["kappa_ratio_avg_over_fullmean"]
        ci = [round(v, 2) for v in ci_percentile(boot[b]["ratio"])]
        th = H3_THRESH[b]
        if ci[0] >= th: verdict = "accept"
        elif ci[1] < th: verdict = "refute"
        else: verdict = "inconclusive"
        H3[str(b)] = {"kappa_avg": pooled_summary[str(b)]["kappa_avg"], "kappa_full_mean": pooled_summary[str(b)]["targets"]["mean"]["kappa"],
                      "ratio": round(ratio, 2), "ci": ci, "threshold": th, "verdict": verdict, "pass_lower_bound_ge_threshold": bool(ci[0] >= th), "upper_bound_below_threshold": bool(ci[1] < th)}
    H3["accept"] = bool(H3["40"]["verdict"] == "accept" and H3["48"]["verdict"] == "accept")
    H3["refute"] = bool(H3["40"]["verdict"] == "refute" or H3["48"]["verdict"] == "refute")
    # empirical small-w pooled tails vs pooled full 95% envelope (descriptive)
    smallw_tails = {}
    for b in (40, 48):
        sg = sorted(r["g6"] for r in pooled[b] if r["source"] == "new")
        smallw_tails[str(b)] = {"q95": round(quantile_sorted(sg, 0.95), 1), "q99": round(quantile_sorted(sg, 0.99), 1), "max": round(sg[-1], 1),
                                "outside_pooled_pooled_q_ci": bool(quantile_sorted(sg, 0.99) > H2[str(b)]["q99_ci"][1] or quantile_sorted(sg, 0.99) < H2[str(b)]["q99_ci"][0])}
    pooled_tail_refuted = bool((not H1["accept"]) or (not H2["accept"]) or any(smallw_tails[str(b)]["outside_pooled_pooled_q_ci"] for b in (40, 48)))
    # compact cells for JSON
    cells_compact = {k: {kk: v[kk] for kk in ("b", "w", "n", "source", "mean_g6", "mean_mitm_adds", "m_full", "q95_g6_descriptive", "q99_g6_descriptive", "peak_m_peak_max")} for k, v in cell_out.items()}
    result = {
        "ok": bool(cert_err == 0 and target_err == 0 and weight_err == 0 and reused_mismatch == 0 and cert_bad == 0 and mfull_err == 0 and mitm_mismatch == 0 and s_ok == 600 and nrows == 400),
        "n_rows_paired": nrows, "n_cells": len(cells_paired), "n_new_rows": sum(r["source_new"] for r in paired), "n_reused_rows": sum(1 - r["source_new"] for r in paired),
        "curves_certified": cert_ok, "cert_errors": cert_err, "target_rule_errors": target_err, "weight_errors": weight_err, "reused_row_mismatches": reused_mismatch,
        "certificates_g6_ok": cert_g6_ok, "certificates_mitm_ok": cert_mitm_ok, "certificate_bad": cert_bad,
        "m_full_formula_mismatches": mfull_err, "mitm_rerun_checked": mitm_checked, "mitm_rerun_matches": mitm_new_ok, "mitm_rerun_mismatches": mitm_mismatch,
        "s02508_rows_ok": s_ok, "cells": cells_compact, "pooled": pooled_summary, "smallw_tails": smallw_tails,
        "H1": H1, "H2": H2, "H3": H3, "pooled_tail_approximation_refuted": pooled_tail_refuted,
        "bootstrap": {"resamples": NB, "seed": SEED_BOOT, "unit": "8 curves per b resampled with replacement, all rows of a curve kept"},
        "elapsed_s_verifier": None,
    }
    # print summaries
    print("INTEGRITY rows", nrows, "cells", len(cells_paired), "new", result["n_new_rows"], "reused", result["n_reused_rows"], "curves", cert_ok, "cert_err", cert_err, "target_err", target_err, "weight_err", weight_err, "reused_mismatch", reused_mismatch, "cert_bad", cert_bad, "mfull_err", mfull_err, "mitm_rerun", mitm_new_ok, "/", mitm_checked, "mismatch", mitm_mismatch)
    for b in (40, 48):
        ps = pooled_summary[str(b)]
        print(f"POOLED b={b} n={ps['n']} (S-02508 {ps['n_s02508']} + new {ps['n_new']}) mean={ps['targets']['mean']['T']} w*_full={ps['targets']['mean']['wstar']} kappa_full={ps['targets']['mean']['kappa']} w*_avg={ps['wstar_avg']} kappa_avg={ps['kappa_avg']} ratio={ps['kappa_ratio_avg_over_fullmean']}")
    print("H1", H1)
    print("H2", {str(b): H2[str(b)] for b in (40, 48)}, "accept", H2["accept"])
    print("H3", {str(b): H3[str(b)] for b in (40, 48)}, "accept", H3["accept"], "refute", H3["refute"])
    print("smallw_tails", smallw_tails, "pooled_tail_approximation_refuted", pooled_tail_refuted)
    print("elapsed_s %.2f" % (time.time() - t0))
    # compact final JSON under 6 KB
    compact = {
        "ok": result["ok"], "n_rows_paired": nrows, "n_cells": len(cells_paired), "n_new_rows": result["n_new_rows"], "n_reused_rows": result["n_reused_rows"],
        "curves_certified": cert_ok, "cert_errors": cert_err, "target_rule_errors": target_err, "weight_errors": weight_err, "reused_row_mismatches": reused_mismatch,
        "certificates_g6_ok": cert_g6_ok, "certificates_mitm_ok": cert_mitm_ok, "certificate_bad": cert_bad,
        "m_full_formula_mismatches": mfull_err, "mitm_rerun_checked": mitm_checked, "mitm_rerun_matches": mitm_new_ok, "mitm_rerun_mismatches": mitm_mismatch,
        "pooled": {str(b): {"n": pooled_summary[str(b)]["n"], "targets": pooled_summary[str(b)]["targets"], "wstar_avg": pooled_summary[str(b)]["wstar_avg"], "kappa_avg": pooled_summary[str(b)]["kappa_avg"], "kappa_ratio_avg_over_fullmean": pooled_summary[str(b)]["kappa_ratio_avg_over_fullmean"]} for b in (40, 48)},
        "cells": {k: {"b": v["b"], "w": v["w"], "source": v["source"], "mean_g6": v["mean_g6"], "mean_mitm_adds": v["mean_mitm_adds"], "m_full": v["m_full"], "q95_g6_descriptive": v["q95_g6_descriptive"], "q99_g6_descriptive": v["q99_g6_descriptive"]} for k, v in cell_out.items()},
        "H1": H1, "H2": H2, "H3": H3, "smallw_tails": smallw_tails, "pooled_tail_approximation_refuted": pooled_tail_refuted,
        "bootstrap": {"resamples": NB, "seed": SEED_BOOT, "unit": "8 curves per b resampled with replacement, all rows of a curve kept"},
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(compact, separators=(",", ":"), sort_keys=True))
    try:
        json.dump(result, open("results_t1973_full.json", "w"), indent=1)
    except Exception:
        pass

if __name__ == "__main__":
    main()
