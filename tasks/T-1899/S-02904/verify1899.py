#!/usr/bin/env python3
"""T-1899 verifier. Standard library only. Recomputes every number in REPORT.md from
camp1899.lzma.b85 and curves1899.json, and rebuilds the jump tables independently of the
engine. Prints one JSON object. Usage: python3 verify1899.py
"""
import base64, collections, json, lzma, math, os, random, statistics as st, sys

HERE = os.path.dirname(os.path.abspath(__file__))
FAIL = []
def need(cond, msg):
    if not cond: FAIL.append(msg)
    return cond

# ---------------------------------------------------------------- curves
def is_prime(n, rounds=40):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    rr = random.Random(12345)
    for _ in range(rounds):
        a = rr.randrange(2, n - 1)
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def padd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        if y1 == 0: return None
        l = (3 * x1 * x1 % p) * pow(2 * y1 % p, p - 2, p) % p
    else:
        l = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

def pmul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = padd(R, Q, p)
        Q = padd(Q, Q, p); k >>= 1
    return R

def check_curves(curves):
    c = {"checked": 0, "p_prime": 0, "r_prime": 0, "P_on_curve": 0, "rP_is_O": 0,
         "beta_cube_root": 0, "lam_cube_root": 0, "endomorphism": 0, "bits_44": 0}
    for cu in curves:
        p, r, b = cu["p"], cu["r"], cu["b"]
        Px, Py = cu["P"]
        c["checked"] += 1
        if p.bit_length() == 44: c["bits_44"] += 1
        if is_prime(p): c["p_prime"] += 1
        if is_prime(r): c["r_prime"] += 1
        if (Py * Py - (Px**3 + b)) % p == 0: c["P_on_curve"] += 1
        if pmul(r, (Px, Py), p) is None: c["rP_is_O"] += 1
        be, lam = cu["beta"], cu["lam"]
        if be != 1 and pow(be, 3, p) == 1: c["beta_cube_root"] += 1
        if lam != 1 and pow(lam, 3, r) == 1: c["lam_cube_root"] += 1
        if pmul(lam, (Px, Py), p) == ((be * Px) % p, Py % p): c["endomorphism"] += 1
    return c

# ------------------------------------------------- jump table, rebuilt from jseed
M64 = (1 << 64) - 1
def splitmix(x):
    x = (x + 0x9E3779B97F4A7C15) & M64
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & M64
    return x ^ (x >> 31)

def jump_table(jseed, r, J):
    s = (jseed ^ 0x9E3779B97F4A7C15) & M64
    ca, cb = [], []
    for _ in range(J):
        s = (s * 6364136223846793005 + 1442695040888963407) & M64
        ca.append(splitmix(s) % r)
        s = (s * 6364136223846793005 + 1442695040888963407) & M64
        cb.append(splitmix(s) % r)
    return ca, cb

def closure_scan(curves):
    """The predictor T-1899 hypothesises: a consecutive forced-index run, or an index pair,
    whose accumulated jump is the identity for every starting point, i.e. (0,0) mod r."""
    tot = {"tables": 0, "pairs_examined": 0, "runs_examined": 0,
           "exact_pair_closures": 0, "exact_run_closures": 0,
           "one_coordinate_pair_closures": 0, "one_coordinate_run_closures": 0}
    worst_pair, worst_run = 0.0, 0.0
    for ci, cu in enumerate(curves):
        r = cu["r"]
        for J in (64, 256):
            for t in range(2):
                jseed = 18990000 + 1000 * ci + 10 * J + t
                ca, cb = jump_table(jseed, r, J)
                tot["tables"] += 1
                best = r; npair = 0
                for i in range(J):
                    cai, cbi = ca[i], cb[i]
                    for j in range(i + 1, J):
                        sa = (cai + ca[j]) % r
                        npair += 1
                        d = min(sa, r - sa) if sa else 0
                        if d < best: best = d
                        if sa == 0:
                            tot["one_coordinate_pair_closures"] += 1
                            if (cbi + cb[j]) % r == 0: tot["exact_pair_closures"] += 1
                tot["pairs_examined"] += npair
                worst_pair = max(worst_pair, best / (r / (2.0 * npair)))
                best = r; nrun = 0
                for i in range(J):
                    sa = 0; sb = 0
                    for L in range(1, J + 1):
                        k = (i + L - 1) % J
                        sa = (sa + ca[k]) % r; sb = (sb + cb[k]) % r
                        if L < 2: continue
                        nrun += 1
                        d = min(sa, r - sa) if sa else 0
                        if d < best: best = d
                        if sa == 0:
                            tot["one_coordinate_run_closures"] += 1
                            if sb == 0: tot["exact_run_closures"] += 1
                tot["runs_examined"] += nrun
                worst_run = max(worst_run, best / (r / (2.0 * nrun)))
    tot["min_pair_distance_over_uniform_scale"] = round(worst_pair, 3)
    tot["min_run_distance_over_uniform_scale"] = round(worst_run, 3)
    return tot

# ---------------------------------------------------------------- campaign rows
def index_rows(rows, cols, arms):
    ix = {k: i for i, k in enumerate(cols)}
    inst = collections.defaultdict(dict)
    for p in rows:
        key = (p[ix["curve"]], p[ix["J"]], p[ix["tab"]], p[ix["start"]], p[ix["tgt"]])
        inst[key][arms[p[ix["arm"]]]] = p
    return ix, inst

def med_ratio(ix, inst, a, b):
    rs = []
    for k, v in inst.items():
        if a not in v or b not in v: continue
        if v[a][ix["ok"]] != 1 or v[b][ix["ok"]] != 1: continue
        rs.append(v[a][ix["adds"]] / v[b][ix["adds"]])
    rs.sort()
    return rs

def nested(y, J, ncur=20, ntab=2, nst=3, ntg=5):
    sel = {k: v for k, v in y.items() if k[1] == J}
    cells = collections.defaultdict(list)
    for k, v in sel.items(): cells[k[:4]].append(v)
    cells = {k: v for k, v in cells.items() if len(v) == ntg}
    if len(cells) != ncur * ntab * nst: return None
    grand = st.mean([x for v in cells.values() for x in v])
    cmean = {k: st.mean(v) for k, v in cells.items()}
    tg = collections.defaultdict(list)
    for k, m in cmean.items(): tg[k[:3]].append(m)
    tmean = {k: st.mean(v) for k, v in tg.items()}
    cg = collections.defaultdict(list)
    for k, m in tmean.items(): cg[k[0]].append(m)
    curmean = {k: st.mean(v) for k, v in cg.items()}
    ss_e = sum((x - cmean[k]) ** 2 for k, v in cells.items() for x in v)
    ss_s = sum(ntg * (cmean[k] - tmean[k[:3]]) ** 2 for k in cmean)
    ss_t = sum(ntg * nst * (tmean[k] - curmean[k[0]]) ** 2 for k in tmean)
    ss_c = sum(ntg * nst * ntab * (curmean[k] - grand) ** 2 for k in curmean)
    ms_e = ss_e / (ncur * ntab * nst * (ntg - 1))
    ms_s = ss_s / (ncur * ntab * (nst - 1))
    ms_t = ss_t / (ncur * (ntab - 1))
    ms_c = ss_c / (ncur - 1)
    v_e = ms_e
    v_d = max(0.0, (ms_s - ms_e) / ntg)
    v_b = max(0.0, (ms_t - ms_s) / (ntg * nst))
    v_a = max(0.0, (ms_c - ms_t) / (ntg * nst * ntab))
    tot = v_e + v_d + v_b + v_a
    return {"n_cells": len(cells),
            "share_target": round(v_e / tot, 4), "share_start": round(v_d / tot, 4),
            "share_table": round(v_b / tot, 4), "share_curve": round(v_a / tot, 4),
            "table_plus_curve_share": round((v_b + v_a) / tot, 4),
            "F_table_over_start": round(ms_t / ms_s, 3),
            "F_curve_over_table": round(ms_c / ms_t, 3),
            "ms_target": round(ms_e, 5), "ms_start": round(ms_s, 5),
            "ms_table": round(ms_t, 5), "ms_curve": round(ms_c, 5)}

def cell_med(ix, inst, a, b):
    y = collections.defaultdict(list)
    for k, v in inst.items():
        if a not in v or b not in v: continue
        if v[a][ix["ok"]] != 1 or v[b][ix["ok"]] != 1: continue
        y[k[:4]].append(v[a][ix["adds"]] / v[b][ix["adds"]])
    return {k: st.median(v) for k, v in y.items() if len(v) >= 3}

def boot_ci(vals, clusters, reps=2000, seed=1899):
    """Cluster bootstrap over curves; vals is {cluster: [values]}."""
    rr = random.Random(seed)
    ks = list(clusters)
    out = []
    for _ in range(reps):
        pick = [ks[rr.randrange(len(ks))] for _ in ks]
        pool = [x for k in pick for x in vals.get(k, [])]
        if pool: out.append(st.median(pool))
    out.sort()
    if not out: return [None, None]
    return [round(out[int(0.025 * len(out))], 4), round(out[int(0.975 * len(out))], 4)]

def main():
    enc = open(os.path.join(HERE, "camp1899.lzma.b85")).read().strip()
    blob = json.loads(lzma.decompress(base64.b85decode(enc)))
    meta = blob["meta"]; arms = meta["arms"]; cols = meta["cols"]
    curves = json.load(open(os.path.join(HERE, "curves1899.json")))
    out = {"task": "T-1899", "rows_A": len(blob["A"]), "rows_B": len(blob["B"]),
           "arms": arms, "design": meta["design"]}
    need(len(curves) == 20, "expected 20 curves, got %d" % len(curves))

    cc = check_curves(curves)
    out["curve_check"] = cc
    for k in ("p_prime", "r_prime", "P_on_curve", "rP_is_O", "beta_cube_root",
              "lam_cube_root", "endomorphism", "bits_44"):
        need(cc[k] == 20, "curve check %s: %d of 20" % (k, cc[k]))
    out["curves_fully_certified"] = min(
        cc[k] for k in ("p_prime", "r_prime", "P_on_curve", "rP_is_O",
                        "beta_cube_root", "lam_cube_root", "endomorphism", "bits_44"))

    out["closure"] = closure_scan(curves)
    out["exact_pair_closures"] = out["closure"]["exact_pair_closures"]
    out["exact_run_closures"] = out["closure"]["exact_run_closures"]
    out["tables_scanned"] = out["closure"]["tables"]

    res = {}
    for camp in ("A", "B"):
        ix, inst = index_rows(blob[camp], cols, arms)
        need(len(inst) == 1200, "%s: expected 1200 instances, got %d" % (camp, len(inst)))
        allok = sum(1 for v in inst.values()
                    if len(v) == 4 and all(v[a][ix["ok"]] == 1 for a in arms))
        need(allok == len(inst), "%s: %d of %d instances have all four arms verified"
             % (camp, allok, len(inst)))
        r = {"instances": len(inst), "all_arms_verified": allok}
        for a, b in (("i1", "rnd"), ("n1", "rnd"), ("i1", "n1"), ("i1w", "i1")):
            rs = med_ratio(ix, inst, a, b)
            r["%s_over_%s" % (a, b)] = {
                "n": len(rs), "median": round(st.median(rs), 4),
                "q1": round(rs[len(rs) // 4], 4), "q3": round(rs[3 * len(rs) // 4], 4),
                "mean": round(sum(rs) / len(rs), 4), "p90": round(rs[int(0.9 * len(rs))], 4)}
        ident = sum(1 for v in inst.values()
                    if "i1" in v and "n1" in v and v["i1"][ix["adds"]] == v["n1"][ix["adds"]])
        r["i1_n1_identical"] = ident
        r["i1_n1_identical_fraction"] = round(ident / len(inst), 4)
        identw = sum(1 for v in inst.values()
                     if "i1" in v and "i1w" in v and v["i1"][ix["adds"]] == v["i1w"][ix["adds"]])
        r["i1_i1w_identical"] = identw
        lo = hi = 0
        for v in inst.values():
            p = v["i1"]
            lo += sum(p[ix["lage%d" % L]] for L in range(2, 5))
            hi += sum(p[ix["lage%d" % L]] for L in range(5, 17))
        r["i1_cycle_entries_lag2_4_mean"] = round(lo / len(inst), 2)
        r["i1_cycle_entries_lag5_16_mean"] = round(hi / len(inst), 4)
        r["noops_total"] = sum(v["i1"][ix["noops"]] for v in inst.values())
        r["noops_instances"] = sum(1 for v in inst.values() if v["i1"][ix["noops"]])
        r["escapes_total"] = sum(v["i1"][ix["escapes"]] for v in inst.values())
        r["noop_rate"] = round(r["noops_total"] / r["escapes_total"], 6)
        samei = sum(v["i1"][ix["samei"]] for v in inst.values())
        escobs = sum(v["i1"][ix["escobs"]] for v in inst.values())
        r["escape_observations"] = escobs
        r["arriving_index_equals_natural"] = samei
        r["same_index_fraction"] = round(samei / escobs, 6) if escobs else None
        r["uniform_index_expectation"] = round(
            sum(1.0 / v["i1"][ix["J"]] for v in inst.values()) / len(inst), 6)
        y = {}
        for k, v in inst.items():
            if v["i1"][ix["ok"]] == 1 and v["rnd"][ix["ok"]] == 1:
                y[k] = math.log(v["i1"][ix["adds"]] / v["rnd"][ix["adds"]])
        r["decomposition"] = {str(J): nested(y, J) for J in (64, 256)}
        res[camp] = r
    out["campaign"] = res

    # held-out label test: label cells from A, measure the contrast again in B
    ixA, instA = index_rows(blob["A"], cols, arms)
    ixB, instB = index_rows(blob["B"], cols, arms)
    cA, cB = cell_med(ixA, instA, "i1", "rnd"), cell_med(ixB, instB, "i1", "rnd")
    common = sorted(set(cA) & set(cB))
    ho = {"cells": len(common)}
    for thr in (1.25, 1.5, 2.0):
        dA = [k for k in common if cA[k] > thr]
        dB = [k for k in common if cB[k] > thr]
        clean = [k for k in common if k not in set(dA)]
        gA = (st.mean([cA[k] for k in dA]) / st.mean([cA[k] for k in clean])) if dA and clean else None
        gB = (st.mean([cB[k] for k in dA]) / st.mean([cB[k] for k in clean])) if dA and clean else None
        tabs = collections.defaultdict(list)
        for k in common: tabs[k[:3]].append(cA[k] > thr)
        any_d = sum(1 for v in tabs.values() if any(v))
        all_d = sum(1 for v in tabs.values() if all(v))
        flip = sum(1 for v in tabs.values() if any(v) and not all(v))
        # the same contrast in A_eff terms: A_eff scales as adds^-2
        ho["thr_%.2f" % thr] = {
            "degraded_cells_A": len(dA), "degraded_cells_B": len(dB),
            "degraded_in_both": len(set(dA) & set(dB)),
            "tables_any_start": any_d, "tables_all_starts": all_d, "tables_flipped": flip,
            "tables": len(tabs),
            "adds_contrast_in_A": round(gA, 4) if gA else None,
            "adds_contrast_same_labels_in_B": round(gB, 4) if gB else None,
            "aeff_contrast_in_A": round(gA * gA, 4) if gA else None,
            "aeff_contrast_same_labels_in_B": round(gB * gB, 4) if gB else None}
        if dA:
            vA = collections.defaultdict(list); vB = collections.defaultdict(list)
            for k in dA:
                vA[k[0]].append(cA[k] ** 2); vB[k[0]].append(cB[k] ** 2)
            ho["thr_%.2f" % thr]["aeff_ratio_ci_A"] = boot_ci(vA, set(k[0] for k in common))
            ho["thr_%.2f" % thr]["aeff_ratio_ci_B"] = boot_ci(vB, set(k[0] for k in common))
    out["heldout"] = ho

    A, B = out["campaign"]["A"], out["campaign"]["B"]
    out["i1_over_rnd_median_A"] = A["i1_over_rnd"]["median"]
    out["i1_over_rnd_median_B"] = B["i1_over_rnd"]["median"]
    out["i1_over_n1_median_A"] = A["i1_over_n1"]["median"]
    out["i1w_over_i1_median_A"] = A["i1w_over_i1"]["median"]
    out["i1_n1_identical_fraction_A"] = A["i1_n1_identical_fraction"]
    out["same_index_fraction_A"] = A["same_index_fraction"]
    out["same_index_fraction_B"] = B["same_index_fraction"]
    out["table_plus_curve_share_64_A"] = A["decomposition"]["64"]["table_plus_curve_share"]
    out["table_plus_curve_share_256_A"] = A["decomposition"]["256"]["table_plus_curve_share"]
    out["table_plus_curve_share_64_B"] = B["decomposition"]["64"]["table_plus_curve_share"]
    out["table_plus_curve_share_256_B"] = B["decomposition"]["256"]["table_plus_curve_share"]
    out["tables_flipped_thr150"] = ho["thr_1.50"]["tables_flipped"]
    out["tables_all_starts_thr150"] = ho["thr_1.50"]["tables_all_starts"]
    out["aeff_contrast_in_A_thr150"] = ho["thr_1.50"]["aeff_contrast_in_A"]
    out["aeff_contrast_heldout_B_thr150"] = ho["thr_1.50"]["aeff_contrast_same_labels_in_B"]
    out["load_average"] = meta["load_average"]
    out["engine_runs"] = meta["engine_runs"]
    cw = meta["campaign_wall_seconds"]
    out["campaign_wall_seconds"] = cw
    out["campaign_wall_minutes"] = round((cw["A"] + cw["B"]) / 60.0, 1)
    out["driver_failures"] = meta["failures"]
    out["failures"] = FAIL
    out["ok"] = not FAIL
    print(json.dumps(out, sort_keys=True))
    return 0 if out["ok"] else 1

if __name__ == "__main__":
    sys.exit(main())
