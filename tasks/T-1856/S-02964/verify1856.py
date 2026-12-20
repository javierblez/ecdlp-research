#!/usr/bin/env python3
"""T-1856 verifier. Standard library only. Recomputes every number in REPORT.md from
camp1856.lzma.b85 and curves1856.json. Prints one JSON object.
Usage: python3 verify1856.py
"""
import base64, collections, json, lzma, math, os, random, statistics as st, sys

HERE = os.path.dirname(os.path.abspath(__file__))
FAIL = []
def need(c, msg):
    if not c: FAIL.append(msg)
    return c

# ----------------------------------------------------------------- curve checks
def is_prime(n, rounds=40):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    rr = random.Random(0xC0FFEE)
    for _ in range(rounds):
        a = rr.randrange(2, n - 1)
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def isqrt(n):
    x = int(n ** 0.5)
    while x * x > n: x -= 1
    while (x + 1) * (x + 1) <= n: x += 1
    return x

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
    c = collections.Counter()
    for cu in curves:
        p, r, b, k, cc = cu["p"], cu["r"], cu["b"], cu["k"], cu["c"]
        Px, Py = cu["P"]
        c["checked"] += 1
        if p == (1 << k) - cc: c["pseudo_mersenne_form"] += 1
        if p % 3 == 1: c["p_is_1_mod_3"] += 1
        if is_prime(p): c["p_prime"] += 1
        if is_prime(r): c["r_prime"] += 1
        if (Py * Py - (Px ** 3 + b)) % p == 0: c["P_on_curve"] += 1
        if pmul(r, (Px, Py), p) is None: c["rP_is_O"] += 1
        be, lam = cu["beta"], cu["lam"]
        if be != 1 and pow(be, 3, p) == 1: c["beta_cube_root"] += 1
        if lam != 1 and pow(lam, 3, r) == 1: c["lam_cube_root"] += 1
        if pmul(lam, (Px, Py), p) == ((be * Px) % p, Py % p): c["endomorphism"] += 1
        if abs(p + 1 - r) <= 2 * isqrt(p) + 2: c["trace_in_hasse"] += 1
        if cc < (1 << 20): c["c_below_2_20"] += 1
    c["c_min"] = min(cu["c"] for cu in curves)
    c["c_max"] = max(cu["c"] for cu in curves)
    return dict(c)

# --------------------------------------------------------------- bootstrap tools
def cluster_boot_median(by_curve, reps=2000, seed=1856):
    rr = random.Random(seed)
    ks = list(by_curve)
    out = []
    for _ in range(reps):
        pool = []
        for _ in ks: pool.extend(by_curve[ks[rr.randrange(len(ks))]])
        if pool: out.append(st.median(pool))
    out.sort()
    if not out: return [None, None]
    return [out[int(0.025 * len(out))], out[int(0.975 * len(out))]]

def argmin_boot(by_curve_by_db, reps=2000, seed=1857):
    """Cluster bootstrap over curves of argmin_DB median(value). Returns the frequency
    with which each DB wins and the 95 per cent interval of the winning DB."""
    rr = random.Random(seed)
    dbs = sorted(by_curve_by_db)
    curves = sorted(set(c for d in dbs for c in by_curve_by_db[d]))
    wins = collections.Counter()
    picks = []
    for _ in range(reps):
        res = [curves[rr.randrange(len(curves))] for _ in curves]
        best, bestv = None, None
        for d in dbs:
            pool = []
            for c in res: pool.extend(by_curve_by_db[d].get(c, []))
            if not pool: continue
            m = st.median(pool)
            if bestv is None or m < bestv: best, bestv = d, m
        if best is not None:
            wins[best] += 1; picks.append(best)
    picks.sort()
    lo = picks[int(0.025 * len(picks))] if picks else None
    hi = picks[int(0.975 * len(picks))] if picks else None
    return {"wins": {str(k): v for k, v in sorted(wins.items())},
            "modal": max(wins, key=wins.get) if wins else None,
            "ci95": [lo, hi]}

# --------------------------------------------------------------------- main
def main():
    enc = open(os.path.join(HERE, "camp1856.lzma.b85")).read().strip()
    blob = json.loads(lzma.decompress(base64.b85decode(enc)))
    meta = blob["meta"]; cols = meta["cols"]
    ix = {k: i for i, k in enumerate(cols)}
    curves = {int(k): v for k, v in blob["curves"].items()}
    SETS, ARMS = meta["sets"], meta["arms"]
    # rows hold set, arm and field as indices; decode the two that are compared as text,
    # and expose the times in seconds and the table size in bytes as derived columns.
    for pas in ("unpaired", "paired"):
        for r in blob[pas]:
            r[ix["set"]] = SETS[r[ix["set"]]]
            r[ix["arm"]] = ARMS[r[ix["arm"]]]
    out = {"task": "T-1856", "design": meta["design"]}

    allc = [c for k in sorted(curves) for c in curves[k]]
    need(len(allc) == 40, "expected 40 curves, got %d" % len(allc))
    cc = check_curves(allc)
    out["curve_check"] = cc
    for k in ("pseudo_mersenne_form", "p_is_1_mod_3", "p_prime", "r_prime", "P_on_curve",
              "rP_is_O", "beta_cube_root", "lam_cube_root", "endomorphism",
              "trace_in_hasse", "c_below_2_20"):
        need(cc.get(k) == 40, "curve check %s: %s of 40" % (k, cc.get(k)))
    out["curves_fully_certified"] = min(
        cc.get(k, 0) for k in ("pseudo_mersenne_form", "p_is_1_mod_3", "p_prime", "r_prime",
                               "P_on_curve", "rP_is_O", "beta_cube_root", "lam_cube_root",
                               "endomorphism", "trace_in_hasse", "c_below_2_20"))

    rows = {p: blob[p] for p in ("unpaired", "paired")}
    out["rows"] = {p: len(rows[p]) for p in rows}
    nok = sum(1 for p in rows for r in rows[p] if r[ix["ok"]] == 1)
    ntot = sum(len(rows[p]) for p in rows)
    out["engine_runs"] = ntot
    out["scalars_verified"] = nok
    need(nok == ntot, "only %d of %d runs recovered the planted scalar" % (nok, ntot))

    # ---------------- per-cell summary, from the unpaired pass (the main grid)
    TPE = meta["design"]["table_bytes_per_entry"]
    def cpu(r): return r[ix["cpu_us"]] / 1e6
    def wall(r): return r[ix["wall_us"]] / 1e6
    def rate(r): return r[ix["adds"]] / cpu(r) if r[ix["cpu_us"]] else 0.0
    def share(r): return r[ix["dp_us"]] / r[ix["cpu_us"]] if r[ix["cpu_us"]] else 0.0
    def tbytes(r): return r[ix["entries"]] * TPE
    cells = {}
    # the per-cell summary, the repeat set and the Montgomery set all come from the
    # unpaired pass; the paired pass carries only its own main grid and is used for the
    # optima, where the planted target is held fixed across DB.
    byset = collections.defaultdict(list)
    for r in blob["unpaired"]: byset[r[ix["set"]]].append(r)
    for r in byset["main"]:
        key = "%d_%d_%s" % (r[ix["bits"]], r[ix["DB"]], r[ix["arm"]])
        cells.setdefault(key, []).append(r)
    cellout = {}
    for key, v in sorted(cells.items()):
        bits, DB, arm = key.split("_")
        bc_rate = collections.defaultdict(list); bc_cpu = collections.defaultdict(list)
        for r in v:
            bc_rate[r[ix["curve"]]].append(rate(r))
            bc_cpu[r[ix["curve"]]].append(cpu(r))
        cellout[key] = {
            "bits": int(bits), "DB": int(DB), "arm": arm, "n": len(v),
            "median_adds": int(st.median([r[ix["adds"]] for r in v])),
            "median_cpu_s": round(st.median([cpu(r) for r in v]), 4),
            "median_wall_s": round(st.median([wall(r) for r in v]), 4),
            "iqr_cpu_s": [round(sorted(cpu(r) for r in v)[len(v)//4], 4),
                          round(sorted(cpu(r) for r in v)[3*len(v)//4], 4)],
            "median_adds_per_s": round(st.median([rate(r) for r in v]), 1),
            "adds_per_s_ci": [round(x, 1) for x in cluster_boot_median(bc_rate)],
            "cpu_s_ci": [round(x, 4) for x in cluster_boot_median(bc_cpu, seed=1858)],
            "median_dp_share": round(st.median([share(r) for r in v]), 5),
            "median_table_bytes": int(st.median([tbytes(r) for r in v])),
            "median_cpu_over_wall": round(st.median(
                [cpu(r) / wall(r) for r in v if wall(r)]), 3),
        }
    out["cells"] = cellout

    # ---------------- repeated-timing dispersion
    rep = collections.defaultdict(list)
    for r in byset["rep"]:
        rep["%d_%d_%s_%d" % (r[ix["bits"]], r[ix["DB"]], r[ix["arm"]], r[ix["curve"]])].append(r)
    cvc, cvw, ident = [], [], 0
    for k, v in rep.items():
        if len(v) < 3: continue
        if len(set(r[ix["adds"]] for r in v)) == 1: ident += 1
        c = [cpu(r) for r in v]; w = [wall(r) for r in v]
        cvc.append(st.pstdev(c) / st.mean(c)); cvw.append(st.pstdev(w) / st.mean(w))
    out["repeat_timing"] = {
        "sets": len(cvc), "sets_with_identical_additions": ident,
        "cpu_cv_median": round(st.median(cvc), 5), "cpu_cv_max": round(max(cvc), 5),
        "wall_cv_median": round(st.median(cvw), 5), "wall_cv_max": round(max(cvw), 5)}
    need(ident == len(cvc), "repeat sets with identical additions: %d of %d" % (ident, len(cvc)))

    # ---------------- paired escape rules on identical instances
    pr = collections.defaultdict(dict)
    for r in byset["main"]:
        pr[(r[ix["bits"]], r[ix["DB"]], r[ix["curve"]], r[ix["tgt"]])][r[ix["arm"]]] = r
    pairs = {}
    for bits in (44, 48):
        for DB in meta["design"]["DB"]:
            ra, rc, rw, bc = [], [], [], collections.defaultdict(list)
            for k, v in pr.items():
                if k[0] != bits or k[1] != DB or "cf" not in v or "rnd" not in v: continue
                a = v["cf"][ix["adds"]] / v["rnd"][ix["adds"]]
                ra.append(a); bc[k[2]].append(a)
                rc.append(cpu(v["cf"]) / cpu(v["rnd"]))
                rw.append(wall(v["cf"]) / wall(v["rnd"]))
            if ra:
                pairs["%d_%d" % (bits, DB)] = {
                    "n": len(ra),
                    "cf_over_rnd_adds": round(st.median(ra), 4),
                    "cf_over_rnd_adds_ci": [round(x, 4) for x in cluster_boot_median(bc)],
                    "cf_over_rnd_cpu": round(st.median(rc), 4),
                    "cf_over_rnd_wall": round(st.median(rw), 4)}
    out["paired_escape"] = pairs

    # ---------------- the optima, from the paired-across-DB pass
    prows = [r for r in blob["paired"] if r[ix["set"]] == "main"]
    opt = {}
    for bits in (44, 48):
        for arm in ("cf", "rnd"):
            adds_d = collections.defaultdict(lambda: collections.defaultdict(list))
            cpu_d = collections.defaultdict(lambda: collections.defaultdict(list))
            wall_d = collections.defaultdict(lambda: collections.defaultdict(list))
            for r in prows:
                if r[ix["bits"]] != bits or r[ix["arm"]] != arm: continue
                DB = r[ix["DB"]]; cv = r[ix["curve"]]
                adds_d[DB][cv].append(r[ix["adds"]])
                cpu_d[DB][cv].append(cpu(r))
                wall_d[DB][cv].append(wall(r))
            if not adds_d: continue
            per_db = {}
            for DB in sorted(adds_d):
                aa = [x for c in adds_d[DB] for x in adds_d[DB][c]]
                ca = [x for c in cpu_d[DB] for x in cpu_d[DB][c]]
                wa = [x for c in wall_d[DB] for x in wall_d[DB][c]]
                per_db[str(DB)] = {
                    "n": len(aa),
                    "median_adds": int(st.median(aa)),
                    "median_cpu_s": round(st.median(ca), 4),
                    "median_wall_s": round(st.median(wa), 4),
                    "median_adds_per_s": round(st.median(
                        [a / c for a, c in zip(aa, ca) if c]), 1)}
            key = "%d_%s" % (bits, arm)
            opt[key] = {
                "per_db": per_db,
                "additions_optimum": argmin_boot(adds_d, seed=1900 + bits),
                "cpu_time_optimum": argmin_boot(cpu_d, seed=2000 + bits),
                "wall_time_optimum": argmin_boot(wall_d, seed=2100 + bits)}
            # the within-instance decomposition time = adds * seconds-per-addition
            base = min(int(d) for d in per_db)
            spa = {d: per_db[d]["median_cpu_s"] / per_db[d]["median_adds"] for d in per_db}
            opt[key]["seconds_per_addition_ns"] = {
                d: round(1e9 * spa[d], 2) for d in sorted(spa, key=int)}
            opt[key]["seconds_per_addition_drop"] = round(
                spa[str(base)] / spa[max(spa, key=lambda d: int(d))], 4)
            opt[key]["additions_rise"] = round(
                per_db[max(per_db, key=lambda d: int(d))]["median_adds"]
                / per_db[str(base)]["median_adds"], 4)
    out["optima"] = opt

    # ---------------- arithmetic: pseudo-Mersenne against Montgomery
    ar = {}
    mont = collections.defaultdict(list)
    for r in byset["mont"]:
        mont["%d_%d_%s" % (r[ix["bits"]], r[ix["DB"]], r[ix["arm"]])].append(rate(r))
    for key, v in sorted(mont.items()):
        if key not in cellout: continue
        pm = cellout[key]["median_adds_per_s"]
        mo = st.median(v)
        ar[key] = {"n_mont": len(v), "pm_adds_per_s": pm,
                   "mont_adds_per_s": round(mo, 1), "mont_over_pm": round(mo / pm, 4)}
    out["arithmetic"] = ar
    out["mont_over_pm_median"] = round(st.median([v["mont_over_pm"] for v in ar.values()]), 4)
    need(all(r[ix["field"]] == 0 for r in byset["main"]),
         "main set is not all pseudo-Mersenne")
    need(all(r[ix["field"]] == 1 for r in byset["mont"]),
         "mont set is not all Montgomery")

    # ---------------- flat scalar mirrors for the sandbox
    for bits in (44, 48):
        for arm in ("cf", "rnd"):
            k = "%d_%s" % (bits, arm)
            if k in opt:
                out["adds_opt_%s" % k] = opt[k]["additions_optimum"]["modal"]
                out["cpu_opt_%s" % k] = opt[k]["cpu_time_optimum"]["modal"]
                out["adds_opt_ci_%s" % k] = opt[k]["additions_optimum"]["ci95"]
                out["cpu_opt_ci_%s" % k] = opt[k]["cpu_time_optimum"]["ci95"]
                out["ns_per_add_drop_%s" % k] = opt[k]["seconds_per_addition_drop"]
                out["adds_rise_%s" % k] = opt[k]["additions_rise"]
    out["dp_share_max"] = round(max(c["median_dp_share"] for c in cellout.values()), 5)
    out["dp_share_min"] = round(min(c["median_dp_share"] for c in cellout.values()), 5)
    out["table_bytes_max"] = max(c["median_table_bytes"] for c in cellout.values())
    out["table_bytes_min"] = min(c["median_table_bytes"] for c in cellout.values())
    out["cpu_over_wall_min"] = round(min(c["median_cpu_over_wall"] for c in cellout.values()), 3)
    out["load_average"] = meta["load_average"]
    out["campaign_wall_seconds"] = meta["campaign_wall_seconds"]
    out["driver_failures"] = meta["failures"]
    out["failures"] = FAIL
    out["ok"] = not FAIL
    print(json.dumps(out, sort_keys=True))
    return 0 if out["ok"] else 1

if __name__ == "__main__":
    sys.exit(main())
