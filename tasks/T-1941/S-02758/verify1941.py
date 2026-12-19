#!/usr/bin/env python3
"""Self-contained verifier for T-1941. Standard library only.

Recomputes from the two shipped tables: the S-02372 cell reproduction with cluster
bootstrap CIs and bare containment, the measured per-cell per-arm end-game constant
kappa, the corrected prediction with measured arm-specific terms and its containment
counts, both readings of the m-slope, and the agreement between the two curve families.
Prints one JSON object on the last line.
"""
import base64, json, lzma, math, os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
A, DBv, W = 2, 10, 64
BITS, JS, MS, ES = (36, 40), (16, 64, 256, 1024), (1, 2, 4, 8, 16), (0, 1)

def read_packed(name):
    txt = open(os.path.join(HERE, name)).read().split("\n")
    meta = json.loads(txt[0][len("#META "):])
    buf = lzma.decompress(base64.b85decode("".join(l.strip() for l in txt[1:] if l.strip())))
    return meta, buf

def varints(buf):
    pos = 0; n = len(buf)
    while pos < n:
        v = 0; sh = 0
        while True:
            b = buf[pos]; pos += 1
            v |= (b & 0x7f) << sh
            if not (b & 0x80): break
            sh += 7
        yield v

def load_peer():
    meta, buf = read_packed("peer_cells.lzma.b85")
    it = varints(buf)
    cells = {}; total = 0
    counts = meta["per_cell_counts"]; ci = 0
    for bits in BITS:
        for J in JS:
            for m in MS:
                for esc in ES:
                    n = counts[ci]; ci += 1
                    lst = []
                    for _ in range(n):
                        cu = next(it); s = next(it); adds = next(it); cens = next(it)
                        lst.append((cu, adds, cens)); total += 1
                    cells[(bits, J, m, esc)] = lst
    return meta, cells, total

def load_solve():
    """(family,bits,J,m,arm) -> list of (curve, solve_since, ok)"""
    meta, buf = read_packed("inst_solve.lzma.b85")
    it = varints(buf); out = {}; total = 0
    for k, n in zip(meta["cells"], meta["per_cell_counts"]):
        lst = []
        for _ in range(n):
            cu = next(it); ss = next(it); ok = next(it)
            lst.append((cu, ss, ok)); total += 1
        out[tuple(k)] = lst
    return meta, out, total

def load_cells():
    """(family,bits,J,m,arm) -> {curve: [sessions, sum_adds, sum_dps, sum_entries, sum_ok]}"""
    meta, buf = read_packed("inst_cells.lzma.b85")
    it = varints(buf); out = {}
    for k, nc in zip(meta["cells"], meta["per_cell_curves"]):
        d = {}
        for _ in range(nc):
            cu = next(it)
            d[cu] = [next(it) for _ in range(5)]
        out[tuple(k)] = d
    return meta, out

def bycurve(lst):
    d = {}
    for cu, adds, cens in lst: d.setdefault(cu, []).append(adds)
    return d

def boot_ratio(l0, l1, B=2000, seed=1941):
    d0, d1 = bycurve(l0), bycurve(l1)
    cs = sorted(set(d0) | set(d1)); rng = random.Random(seed); v = []
    for _ in range(B):
        sub = [rng.choice(cs) for _ in cs]
        a = sum(x for c in sub for x in d0.get(c, []))
        b = sum(x for c in sub for x in d1.get(c, []))
        if b: v.append(a/b)
    v.sort()
    return v[int(0.025*len(v))], v[min(len(v)-1, int(0.975*len(v)))]

def kappa_table(solve, family):
    """(bits,J,m,arm) -> dict(kappa, n, per-curve [count, sum]) for one curve family"""
    out = {}
    for k, lst in solve.items():
        if k[0] != family: continue
        bc = {}
        for cu, ss, ok in lst:
            e = bc.setdefault(cu, [0, 0]); e[0] += 1; e[1] += ss
        n = sum(v[0] for v in bc.values()); sm = sum(v[1] for v in bc.values())
        if not n: continue
        out[k[1:]] = dict(kappa=(sm/n)/(2.0*(1 << DBv)), n=n, bc=bc)
    return out

def kappa_ci(info, B=1500, seed=5):
    cs = sorted(info["bc"]); rng = random.Random(seed); v = []
    for _ in range(B):
        sub = [rng.choice(cs) for _ in cs]
        n = sum(info["bc"][c][0] for c in sub); s = sum(info["bc"][c][1] for c in sub)
        if n: v.append((s/n)/(2.0*(1 << DBv)))
    v.sort()
    return v[int(0.025*len(v))], v[min(len(v)-1, int(0.975*len(v)))]

def slope(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    return sum((a-mx)*(b-my) for a, b in zip(xs, ys)) / sum((a-mx)**2 for a in xs)

def main():
    fail = []
    pmeta, cells, ptotal = load_peer()
    if ptotal != pmeta["rows"]: fail.append("peer row count %d != %d" % (ptotal, pmeta["rows"]))
    imeta, solve, itotal = load_solve()
    if itotal != imeta["rows"]: fail.append("inst row count %d != %d" % (itotal, imeta["rows"]))
    unsolved = sum(1 for v in solve.values() for x in v if x[2] != 1)
    if unsolved: fail.append("%d unsolved instrumented sessions" % unsolved)
    cmeta, icells = load_cells()
    for k, lst in solve.items():
        d = icells.get(k)
        if not d: fail.append("no aggregate for cell %s" % (k,)); continue
        if sum(v[0] for v in d.values()) != len(lst):
            fail.append("aggregate/session mismatch in cell %s" % (k,))

    out = {"ok": False, "task": "T-1941",
           "peer_rows": ptotal, "peer_censored": sum(1 for v in cells.values() for x in v if x[2]),
           "inst_rows": itotal, "inst_cells": len(solve),
           "inst_families": sorted(set(k[0] for k in solve)),
           "per_target": {}, "ratio": {}, "ratio_ci": {},
           "bare_nonJ16": 0, "bare_J16": 0,
           "kappa_mine": {}, "kappa_peer": {}, "kappa_family_ratio": {},
           "arms_disjoint": 0, "arms_compared": 0,
           "containment": {}, "m_slope": {}}

    # ---- cell table and bare containment ----
    for bits in BITS:
        for J in JS:
            x = (1 << DBv)/float(A*J); tgt = math.sqrt(1.0 + x)
            for m in MS:
                l0, l1 = cells[(bits, J, m, 0)], cells[(bits, J, m, 1)]
                pt0 = sum(v[1] for v in l0)/len(l0)/m
                pt1 = sum(v[1] for v in l1)/len(l1)/m
                R = sum(v[1] for v in l0)/sum(v[1] for v in l1)
                lo, hi = boot_ratio(l0, l1)
                key = "%d_%d_%d" % (bits, J, m)
                out["per_target"][key] = [round(pt0), round(pt1)]
                out["ratio"][key] = round(R, 4)
                out["ratio_ci"][key] = [round(lo, 4), round(hi, 4)]
                if lo <= tgt <= hi:
                    if J == 16: out["bare_J16"] += 1
                    else: out["bare_nonJ16"] += 1

    # ---- measured kappa, both families ----
    KM = kappa_table(solve, 0); KP = kappa_table(solve, 1)
    for k, info in sorted(KM.items()):
        lo, hi = kappa_ci(info)
        out["kappa_mine"]["%d_%d_%d_%d" % k] = [round(info["kappa"], 4), round(lo, 4), round(hi, 4), info["n"]]
    for k, info in sorted(KP.items()):
        lo, hi = kappa_ci(info)
        out["kappa_peer"]["%d_%d_%d_%d" % k] = [round(info["kappa"], 4), round(lo, 4), round(hi, 4), info["n"]]
        if k in KM:
            out["kappa_family_ratio"]["%d_%d_%d_%d" % k] = round(info["kappa"]/KM[k]["kappa"], 4)

    # ---- DP spacing and entries per DP, the mechanism check ----
    sp = {}
    for k, d in icells.items():
        if k[0] != 0: continue
        ns = sum(v[0] for v in d.values())
        ad = sum(v[1] for v in d.values()); dp = sum(v[2] for v in d.values())
        en = sum(v[3] for v in d.values())
        if not ns or not dp: continue
        sp["%d_%d_%d_%d" % k[1:]] = [round(ad/dp, 1), round(dp/en, 3) if en else None, ns]
    out["dp_spacing"] = sp
    nonj16 = [v for kk, v in sp.items() if kk.split("_")[1] != "16"]
    j16 = [v for kk, v in sp.items() if kk.split("_")[1] == "16"]
    if nonj16:
        out["dp_spacing_summary"] = {
            "nonJ16_spacing_min": min(v[0] for v in nonj16), "nonJ16_spacing_max": max(v[0] for v in nonj16),
            "nonJ16_entries_min": min(v[1] for v in nonj16), "nonJ16_entries_max": max(v[1] for v in nonj16),
            "J16_spacing_min": min(v[0] for v in j16) if j16 else None,
            "J16_spacing_max": max(v[0] for v in j16) if j16 else None,
            "J16_entries_max": max(v[1] for v in j16) if j16 else None}

    # ---- are the two arms' terms disjoint? ----
    for bits in BITS:
        for J in JS:
            for m in MS:
                a, b = KM.get((bits, J, m, 1)), KM.get((bits, J, m, 2))
                if not a or not b: continue
                la, ha = kappa_ci(a); lb, hb = kappa_ci(b)
                out["arms_compared"] += 1
                if ha < lb or hb < la: out["arms_disjoint"] += 1

    # ---- containment with measured arm-specific terms ----
    for rule in ("measured_arm_specific", "measured_common", "assumed_043_070"):
        nn = bare = ovl = strict = 0
        for bits in BITS:
            for J in (64, 256, 1024):
                x = (1 << DBv)/float(A*J); R = math.sqrt(1.0 + x)
                for m in MS:
                    l0, l1 = cells[(bits, J, m, 0)], cells[(bits, J, m, 1)]
                    sess1 = sum(v[1] for v in l1)/len(l1)
                    lo, hi = boot_ratio(l0, l1)
                    if rule == "assumed_043_070":
                        bands = [(0.43, 0.43), (0.70, 0.70)]
                    else:
                        a, b = KM.get((bits, J, m, 1)), KM.get((bits, J, m, 2))
                        if not a or not b: continue
                        la, ha = kappa_ci(a); lb, hb = kappa_ci(b)
                        if rule == "measured_common":
                            c0 = 0.5*(a["kappa"] + b["kappa"])
                            bands = [(c0, c0)]
                        else:
                            bands = [(k0, k1) for k0 in (la, ha) for k1 in (lb, hb)]
                    preds = []
                    for (k0, k1) in bands:
                        e0 = k0*W*(1 << DBv); e1 = k1*W*(1 << DBv); D1 = sess1 - e1
                        if D1 > 0: preds.append((R*D1 + e0)/(D1 + e1))
                    if not preds: continue
                    plo, phi = min(preds), max(preds)
                    nn += 1
                    bare += (lo <= R <= hi)
                    ovl += (lo <= phi and plo <= hi)
                    strict += (lo <= plo and phi <= hi)
        out["containment"][rule] = dict(n=nn, bare=bare, overlap=ovl, strict=strict)
    cb_counts = out["containment"]["assumed_043_070"]
    cm_counts = out["containment"]["measured_arm_specific"]

    # ---- m-slopes, log(ratio) against log(m), the corpus convention ----
    def series_slopes(B=1200, seed=404):
        pts_by = {}
        for bits in BITS:
            for J in (64, 256, 1024):
                R = math.sqrt(1.0 + (1 << DBv)/float(A*J))
                pts = []
                for m in MS:
                    a, b = KM.get((bits, J, m, 1)), KM.get((bits, J, m, 2))
                    if not a or not b: continue
                    pts.append((m, cells[(bits, J, m, 0)], cells[(bits, J, m, 1)],
                                a["kappa"], b["kappa"]))
                if len(pts) >= 3: pts_by[(bits, J, R)] = pts
        res = {}
        for key, pts in pts_by.items():
            bits, J, R = key
            rng = random.Random(seed + 7*bits + J)
            draws = {"raw": [], "pred": [], "corr": []}
            point = None
            for it in range(B + 1):
                lm, ya, yb, yc = [], [], [], []
                bad = False
                for m, l0, l1, k0, k1 in pts:
                    d0, d1 = bycurve(l0), bycurve(l1)
                    cs = sorted(set(d0) | set(d1))
                    sub = cs if it == 0 else [rng.choice(cs) for _ in cs]
                    v0 = [v for c in sub for v in d0.get(c, [])]
                    v1 = [v for c in sub for v in d1.get(c, [])]
                    if not v0 or not v1: bad = True; break
                    s0 = sum(v0)/len(v0); s1 = sum(v1)/len(v1)
                    e0 = k0*W*(1 << DBv); e1 = k1*W*(1 << DBv)
                    if s1 - e1 <= 0 or s0 - e0 <= 0: bad = True; break
                    lm.append(math.log(m))
                    ya.append(math.log(s0/s1))
                    yb.append(math.log((R*(s1 - e1) + e0)/s1))
                    yc.append(math.log((s0 - e0)/(s1 - e1)))
                if bad: continue
                trip = (slope(lm, ya), slope(lm, yb), slope(lm, yc))
                if it == 0: point = trip
                else:
                    draws["raw"].append(trip[0]); draws["pred"].append(trip[1]); draws["corr"].append(trip[2])
            if point is None or not draws["raw"]: continue
            def ci(k):
                v = sorted(draws[k]); return [round(v[int(0.025*len(v))], 4),
                                              round(v[min(len(v)-1, int(0.975*len(v)))], 4)]
            res["%d_%d" % (bits, J)] = dict(
                n=len(pts), raw=round(point[0], 4), pred=round(point[1], 4), corr=round(point[2], 4),
                ci_raw=ci("raw"), ci_pred=ci("pred"), ci_corr=ci("corr"))
        return res
    sl = series_slopes()
    out["m_slope_series"] = sl
    msl_out = {}
    if sl:
        msl_out = {
            "raw_mean": round(sum(v["raw"] for v in sl.values())/len(sl), 4),
            "prediction_mean": round(sum(v["pred"] for v in sl.values())/len(sl), 4),
            "data_corrected_mean": round(sum(v["corr"] for v in sl.values())/len(sl), 4),
            "series": len(sl),
            "corr_below_pred": sum(1 for v in sl.values() if v["corr"] < v["pred"]),
            "corr_ci_excludes_pred": sum(1 for v in sl.values()
                                         if v["ci_corr"][1] < v["ci_pred"][0] or v["ci_pred"][1] < v["ci_corr"][0])}
        out["m_slope"] = msl_out

    # ---- transfer-free feasibility: can ANY (k0,k1) contain every cell? ----
    E = float(W * (1 << DBv)); KMAX = 2.0
    consl = []
    for bits in BITS:
        for J in JS:
            R = math.sqrt(1.0 + (1 << DBv)/float(A*J))
            for m in MS:
                l0, l1 = cells[(bits, J, m, 0)], cells[(bits, J, m, 1)]
                S1 = sum(v[1] for v in l1)/len(l1)
                lo, hi = boot_ratio(l0, l1)
                consl.append(dict(bits=bits, J=J, m=m, R=R, S1=S1, lo=lo, hi=hi,
                                  A=(lo - R)*S1/E, B=(hi - R)*S1/E))
    def feasible(sub, step=0.001):
        k1 = 0.0
        while k1 <= KMAX + 1e-9:
            lo_, hi_ = 0.0, KMAX
            for c in sub:
                if c["S1"] - k1*E <= 0: lo_, hi_ = 1.0, 0.0; break
                a = c["A"] + c["R"]*k1; b = c["B"] + c["R"]*k1
                if a > lo_: lo_ = a
                if b < hi_: hi_ = b
            if lo_ <= hi_: return True
            k1 += step
        return False
    nj = [c for c in consl if c["J"] != 16]
    feas = {"kmax": KMAX, "all_nonJ16": feasible(nj),
            "bits36": feasible([c for c in nj if c["bits"] == 36]),
            "bits40": feasible([c for c in nj if c["bits"] == 40]),
            "J16": feasible([c for c in consl if c["J"] == 16])}
    for bits in BITS:
        for J in (64, 256, 1024):
            feas["series_%d_%d" % (bits, J)] = feasible([c for c in nj if c["bits"] == bits and c["J"] == J])
    # per-cell minimum coefficient magnitude needed, and the additive share
    need = {}; share_by_m = {}
    for c in nj:
        R, S1 = c["R"], c["S1"]
        slo, shi = c["lo"] - R, c["hi"] - R
        if slo <= 0.0 <= shi: k, d = 0.0, "bare"
        elif shi < 0: k, d = -shi*S1/(E*R), "down"
        else: k, d = slo*S1/E, "up"
        need["%d_%d_%d" % (c["bits"], c["J"], c["m"])] = [round(k, 3), d]
        a, b = KM.get((c["bits"], c["J"], c["m"], 1)), KM.get((c["bits"], c["J"], c["m"], 2))
        if a and b:
            share_by_m.setdefault(c["m"], []).append(0.5*(a["kappa"] + b["kappa"])*E/S1)
    feas["needed_coefficient"] = need
    feas["directions"] = {d: sum(1 for v in need.values() if v[1] == d) for d in ("bare", "up", "down")}
    feas["max_needed_down"] = round(max([v[0] for v in need.values() if v[1] == "down"] or [0]), 3)
    out["feasibility"] = feas
    out["share_by_m"] = {str(m): round(sum(v)/len(v), 5) for m, v in sorted(share_by_m.items())}

    # ---- do the flips track the additive share? ----
    fl, nfl = [], []
    for c in nj:
        R, S1 = c["R"], c["S1"]
        bare = c["lo"] <= R <= c["hi"]
        p = [R - (R - 1.0)*k*E/S1 for k in (0.43, 0.70)]
        ovl = (c["lo"] <= max(p) and min(p) <= c["hi"])
        sh = 0.565*E/S1
        if not bare:
            (fl if ovl else nfl).append(sh)
    if fl and nfl:
        ys = [1.0]*len(fl) + [0.0]*len(nfl); xs = fl + nfl
        mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
        num = sum((a-mx)*(b-my) for a, b in zip(xs, ys))
        den = math.sqrt(sum((a-mx)**2 for a in xs)*sum((b-my)**2 for b in ys))
        out["flip_vs_share"] = {"flipped": len(fl), "still_excluded": len(nfl),
                                "mean_share_flipped": round(sum(fl)/len(fl), 5),
                                "mean_share_excluded": round(sum(nfl)/len(nfl), 5),
                                "point_biserial_r": round(num/den if den else 0.0, 4)}

    # ---- curve-family comparison, where both families cover a cell ----
    fam = {"compared": 0, "overlapping": 0, "cells": {}}
    for k, info in sorted(KP.items()):
        if k not in KM: continue
        la, ha = kappa_ci(KM[k]); lb, hb = kappa_ci(info)
        ovl = not (ha < lb or hb < la)
        fam["compared"] += 1; fam["overlapping"] += ovl
        fam["cells"]["%d_%d_%d_%d" % k] = [round(KM[k]["kappa"], 4), round(info["kappa"], 4),
                                           round(info["kappa"]/KM[k]["kappa"], 4), bool(ovl),
                                           KM[k]["n"], info["n"]]
    out["curve_family"] = fam
    out["family_cells_compared"] = fam["compared"]
    out["family_cells_overlapping"] = fam["overlapping"]

    # ---- flat mirrors, for pinning in reproduce.expected ----
    out["feasible_any_nonJ16"] = feas["all_nonJ16"]
    out["feasible_any_36bit"] = feas["bits36"]
    out["feasible_any_40bit"] = feas["bits40"]
    out["feasible_any_J16"] = feas["J16"]
    out["feasible_series_count"] = sum(1 for k, v in feas.items() if k.startswith("series_") and v)
    out["needed_down_max"] = feas["max_needed_down"]
    out["cells_needing_down"] = feas["directions"]["down"]
    out["cells_needing_up"] = feas["directions"]["up"]
    out["band_overlap_nonJ16"] = cb_counts["overlap"]
    out["measured_overlap_nonJ16"] = cm_counts["overlap"]
    out["measured_flips"] = cm_counts["overlap"] - cm_counts["bare"]
    out["flips"] = out["flip_vs_share"]["flipped"]
    out["flip_point_biserial_r"] = out["flip_vs_share"]["point_biserial_r"]
    out["m_slope_raw_mean"] = msl_out["raw_mean"]
    out["m_slope_prediction_mean"] = msl_out["prediction_mean"]
    out["m_slope_corrected_mean"] = msl_out["data_corrected_mean"]
    out["m_slope_corr_below_pred"] = msl_out["corr_below_pred"]

    out["ok"] = (len(fail) == 0)
    out["failures"] = fail
    print(json.dumps(out, sort_keys=True))
    return 0 if out["ok"] else 1

if __name__ == "__main__":
    sys.exit(main())
