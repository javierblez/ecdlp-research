#!/usr/bin/env python3
r"""Fresh stdlib verifier for T-2315 (independent implementation).

Recomputes everything from scratch from the two verified data packs:
  * data_pack_t2308.b85  (S-02908, T-2308; 200 tables 6800..6999 x salts 347..366)
  * data_pack_2289.b85   (S-02899, T-2298 baseline S-02878 data; tables 5040..5239 x salts 295..314)
Checks pack and raw SHA-256, decodes zlib+base85 (l16: u24le, detP: u8),
checks rows_t2308.json equals the decoded grid, recomputes the T-2308 primary
raw readout, the state-residualized endpoints (primary, strict h1-rare>=2,
even/odd, alternating-block and contiguous-block h2 splits), state-mix
counts, raw-vs-residual decomposition, exact label-permutation tests and
table/curve bootstrap CIs, the S-02878 held-out-split reproduction check, and
the pre-registered secondary verdict. Compares its compact JSON with
reproduce.expected; prints compact JSON on stdout; exit 0 on PASS.
"""
import base64
import hashlib
import json
import math
import os
import random
import sys
import time
import zlib

N = 16_000_000
J = 8
DEEP = 32_000_000
MAX_EXPECTED = 6144
B_PERM = 20000
B_BOOT = 5000
SEED0 = 20261220
PACK_T = "5e6abdcef53ba8e5acb748dded1ee989ff125681f0ba9414d77b82be7c7a8e1e"
RAW_T = "035b37909e02a3465f9fa6227cc0512ec4bcab35e8d22025b0607210fbfb9d78"
PACK_B = "b3b7ecaa18d8b36d222a813c4a201e326e5acb96f801c7f21af194d2b4894526"
RAW_B = "58dadb7a86256edf79be9db8f2deb9384987da8ec46d3c858e85b6a2760da7a8"
H2 = list(range(10, 20))
SPLIT_SPECS = [
    ("even_357_359_361_363_365", [10, 12, 14, 16, 18]),
    ("odd_358_360_362_364_366", [11, 13, 15, 17, 19]),
    ("alt2A_357_358_361_362_365_366", [10, 11, 14, 15, 18, 19]),
    ("alt2B_359_360_363_364", [12, 13, 16, 17]),
    ("block_first5_357_361", [10, 11, 12, 13, 14]),
    ("block_last5_362_366", [15, 16, 17, 18, 19]),
]


def read_pack(path, pack_sha, raw_sha, failures):
    blob = open(path, "rb").read()
    if hashlib.sha256(blob).hexdigest() != pack_sha:
        failures.append("pack sha mismatch for " + os.path.basename(path))
    payload = zlib.decompress(base64.b85decode("".join(blob.decode("utf-8").split())))
    if hashlib.sha256(payload).hexdigest() != raw_sha:
        failures.append("raw sha mismatch for " + os.path.basename(path))
    if len(payload) != 16000:
        failures.append("payload length %d != 16000" % len(payload))
    grid = {}
    for i in range(4000):
        l16 = payload[4 * i] | payload[4 * i + 1] << 8 | payload[4 * i + 2] << 16
        detp = payload[4 * i + 3]
        grid[(i // 20, i % 20)] = [l16, detp]
    return grid


def candidate_state(l16, P):
    m = max(1, (P * l16 + N - 1) // N)
    cap = N * m // P
    r = l16 / cap
    tau = max(N * (1.0 - r), 1.0)
    return m, cap, r, tau


def validation(grid):
    deep = cand = exact = 0
    ndmax = 0
    dmin = None
    dminp = None
    dhist = {}
    for (t, s), (l16, P) in grid.items():
        prod = J * l16
        if prod > DEEP:
            deep += 1
            dhist[P] = dhist.get(P, 0) + 1
            dmin = prod if dmin is None or prod < dmin else dmin
            dminp = P if dminp is None or P < dminp else dminp
        elif prod > ndmax:
            ndmax = prod
        if P >= 6:
            cand += 1
            m, cap, r, tau = candidate_state(l16, P)
            if l16 == cap:
                exact += 1
    return {"n_runs": 4000, "deep_rows": deep, "cand_rows_detP_ge6": cand,
            "nondeep_max_prod": ndmax, "deep_min_prod": dmin,
            "deep_detp_min": dminp, "exact_cap_hits": exact,
            "deep_detp_hist": {str(k): dhist[k] for k in sorted(dhist)}}


def h1_classes(grid):
    klass = {}
    ndeep = {}
    for t in range(200):
        deep = [(grid[(t, s)][0], grid[(t, s)][1]) for s in range(10) if J * grid[(t, s)][0] > DEEP]
        ndeep[t] = len(deep)
        klass[t] = "none" if not deep else ("P6" if any(P == 6 for l, P in deep) else "rare")
    return klass, ndeep


def pct(v, q):
    return v[int(q * (len(v) - 1))]


def endpoint(grid, h2pos, seed):
    klass, ndeep = h1_classes(grid)
    counts = {c: sum(1 for t in klass if klass[t] == c) for c in ("rare", "P6", "none")}
    occ = {}
    for t in range(200):
        rows = []
        for s in h2pos:
            l16, P = grid[(t, s)]
            if P >= 6:
                m, cap, r, tau = candidate_state(l16, P)
                if r >= 0.5:
                    rows.append((P, m, math.log2(tau)))
        occ[t] = rows
    cell_vals = {}
    for t in range(200):
        for P, m, lt in occ[t]:
            cell_vals.setdefault((P, m), []).append(lt)
    cell_mean = {k: sum(v) / len(v) for k, v in cell_vals.items()}
    tbl_raw, tbl_res = {}, {}
    for t in range(200):
        if occ[t]:
            tbl_raw[t] = sum(x[2] for x in occ[t]) / len(occ[t])
            tbl_res[t] = sum(x[2] - cell_mean[(x[0], x[1])] for x in occ[t]) / len(occ[t])

    def m(v):
        return sum(v) / len(v)

    def group(pred, seed_off):
        rare = [t for t in range(200) if pred(t) and t in tbl_raw]
        p6 = [t for t in range(200) if klass[t] == "P6" and t in tbl_raw]
        ra = [tbl_raw[t] for t in rare]
        pa = [tbl_raw[t] for t in p6]
        rr = [tbl_res[t] for t in rare]
        pr = [tbl_res[t] for t in p6]
        rd = m(ra) - m(pa)
        sd = m(rr) - m(pr)
        pv = {}
        for name, a, b, obs, off in (("raw", ra, pa, rd, 1), ("res", rr, pr, sd, 2)):
            pool = list(a) + list(b)
            n1, n2 = len(a), len(b)
            rng = random.Random(seed + off)
            ge = two = 0
            for _ in range(B_PERM):
                rng.shuffle(pool)
                d = sum(pool[:n1]) / n1 - sum(pool[n1:]) / n2
                if d >= obs - 1e-12:
                    ge += 1
                if abs(d) >= abs(obs) - 1e-12:
                    two += 1
            pv[name] = ((ge + 1) / (B_PERM + 1), (two + 1) / (B_PERM + 1))
        rng = random.Random(seed + 3)
        btr, btw = [], []
        for _ in range(B_BOOT):
            ia = [rng.randrange(len(rr)) for _ in range(len(rr))]
            ib = [rng.randrange(len(pr)) for _ in range(len(pr))]
            btr.append(sum(rr[i] for i in ia) / len(ia) - sum(pr[i] for i in ib) / len(ib))
            btw.append(sum(ra[i] for i in ia) / len(ia) - sum(pa[i] for i in ib) / len(ib))
        btr.sort()
        btw.sort()
        byc = {}
        for t in range(200):
            c = t // 10
            if t in rare:
                byc.setdefault(c, ([], []))[0].append((tbl_raw[t], tbl_res[t]))
            elif t in p6:
                byc.setdefault(c, ([], []))[1].append((tbl_raw[t], tbl_res[t]))
        cs = sorted(set(t // 10 for t in rare + p6))
        rng = random.Random(seed + 4)
        bcr, bcw = [], []
        for _ in range(B_BOOT):
            samp = [cs[rng.randrange(len(cs))] for _ in range(len(cs))]
            ar = [x[1] for c in samp for x in byc.get(c, ([], []))[0]]
            br = [x[1] for c in samp for x in byc.get(c, ([], []))[1]]
            aw = [x[0] for c in samp for x in byc.get(c, ([], []))[0]]
            bw = [x[0] for c in samp for x in byc.get(c, ([], []))[1]]
            if ar and br:
                bcr.append(sum(ar) / len(ar) - sum(br) / len(br))
                bcw.append(sum(aw) / len(aw) - sum(bw) / len(bw))
        bcr.sort()
        bcw.sort()
        sg = {"rare": {}, "P6": {}}
        for t in range(200):
            g = "rare" if t in rare else ("P6" if t in p6 else None)
            if g:
                for P, mm, lt in occ[t]:
                    k = "%d,%d" % (P, mm)
                    sg[g][k] = sg[g].get(k, 0) + 1
        return {"n_rare": len(rare), "n_P6": len(p6),
                "raw_rare": m(ra), "raw_P6": m(pa), "raw_diff": rd,
                "res_rare": m(rr), "res_P6": m(pr), "res_diff": sd,
                "state_explained": rd - sd,
                "state_explained_frac": ((rd - sd) / rd) if rd != 0 else None,
                "p_raw_1s": pv["raw"][0], "p_raw_2s": pv["raw"][1],
                "p_res_1s": pv["res"][0], "p_res_2s": pv["res"][1],
                "boot_raw_95": [pct(btw, 0.025), pct(btw, 0.975)],
                "boot_res_95": [pct(btr, 0.025), pct(btr, 0.975)],
                "curve_raw_95": [pct(bcw, 0.025), pct(bcw, 0.975)],
                "curve_res_95": [pct(bcr, 0.025), pct(bcr, 0.975)],
                "state_rows_by_group": sg}

    res = {"primary": group(lambda t: klass[t] == "rare", 0),
           "strict_ge2": group(lambda t: klass[t] == "rare" and ndeep[t] >= 2, 0),
           "h1_classes": counts,
           "state_cells_all": {"%d,%d" % k: len(cell_vals[k]) for k in sorted(cell_vals)}}
    rare_all = [t for t in range(200) if klass[t] == "rare"]
    p6_all = [t for t in range(200) if klass[t] == "P6"]

    def h2deep(t):
        return sum(1 for s in H2 if J * grid[(t, s)][0] > DEEP)

    rm = sum(h2deep(t) for t in rare_all) / len(rare_all)
    pm = sum(h2deep(t) for t in p6_all) / len(p6_all)
    res["h2_deep_rate"] = {"rare_mean": rm, "P6_mean": pm, "ratio": rm / pm}
    return res


def verdict(rd, p2s):
    if rd >= 0.30 and p2s < 0.05:
        return "supports"
    if rd <= 0.0:
        return "refutes"
    return "inconclusive"


def r4(x):
    return round(x, 4)


def r5(x):
    return round(x, 5)


def cg(g, raw=True, res=True):
    d = {"n_rare": g["n_rare"], "n_P6": g["n_P6"]}
    if raw:
        d.update({"raw_rare": r4(g["raw_rare"]), "raw_P6": r4(g["raw_P6"]),
                  "raw_diff": r4(g["raw_diff"]), "p_raw_1s": r5(g["p_raw_1s"]),
                  "p_raw_2s": r5(g["p_raw_2s"])})
    if res:
        d.update({"res_rare": r4(g["res_rare"]), "res_P6": r4(g["res_P6"]),
                  "res_diff": r4(g["res_diff"]), "state_explained": r4(g["state_explained"]),
                  "state_frac": r4(g["state_explained_frac"]),
                  "p_res_1s": r5(g["p_res_1s"]), "p_res_2s": r5(g["p_res_2s"]),
                  "boot_res_95": [r4(g["boot_res_95"][0]), r4(g["boot_res_95"][1])],
                  "curve_res_95": [r4(g["curve_res_95"][0]), r4(g["curve_res_95"][1])],
                  "verdict": verdict(g["res_diff"], g["p_res_2s"])})
    return d


def main(base):
    t0 = time.time()
    failures = []
    packdir = base
    grid_t = read_pack(os.path.join(packdir, "data_pack_t2308.b85"), PACK_T, RAW_T, failures)
    grid_b = read_pack(os.path.join(packdir, "data_pack_2289.b85"), PACK_B, RAW_B, failures)
    rows_obj = json.load(open(os.path.join(base, "rows_t2308.json"), encoding="utf-8"))
    shipped = rows_obj["grid"]
    for i in range(4000):
        if [grid_t[(i // 20, i % 20)][0], grid_t[(i // 20, i % 20)][1]] != shipped[i]:
            failures.append("rows_t2308.json mismatch at index %d" % i)
            break
    exp_raw = open(os.path.join(base, "reproduce.expected"), "rb").read()
    expected = json.loads(exp_raw.decode("utf-8"))
    if len(exp_raw) >= MAX_EXPECTED:
        failures.append("reproduce.expected is %d bytes (>= %d)" % (len(exp_raw), MAX_EXPECTED))

    val_t = validation(grid_t)
    val_b = validation(grid_b)
    full = endpoint(grid_t, H2, SEED0)
    splits = {}
    for i, (name, pos) in enumerate(SPLIT_SPECS):
        splits[name] = endpoint(grid_t, pos, SEED0 + 100 * (i + 1))
    ref = endpoint(grid_b, H2, SEED0)

    sg = full["primary"]["state_rows_by_group"]
    rare_rows = sum(sg["rare"].values())
    p6_rows = sum(sg["P6"].values())
    all_rows = sum(full["state_cells_all"].values())
    v = verdict(full["primary"]["res_diff"], full["primary"]["p_res_2s"])

    got = {
        "task": "T-2315",
        "status": "PASS_T2315",
        "verified": True,
        "verdict": v,
        "rule": "supports if res_diff>=0.30 and perm_p2s<0.05; refutes if res_diff<=0; else inconclusive",
        "pack_t2308_sha256": PACK_T,
        "pack_2289_sha256": PACK_B,
        "t2308_validation": {
            "deep_rows": val_t["deep_rows"], "cand_rows": val_t["cand_rows_detP_ge6"],
            "nondeep_max_prod": val_t["nondeep_max_prod"], "deep_min_prod": val_t["deep_min_prod"],
            "deep_detp_min": val_t["deep_detp_min"], "exact_cap_hits": val_t["exact_cap_hits"],
        },
        "t2308_h1_classes": full["h1_classes"],
        "t2308_h2_full": {
            "h2_occ_rows_all_tables": all_rows, "h2_occ_rows_rare_p6": rare_rows + p6_rows,
            "h2_occ_rows_rare": rare_rows, "h2_occ_rows_P6": p6_rows,
            "h2_state_cells": len(full["state_cells_all"]),
            "h2_deep_rate_rare": r4(full["h2_deep_rate"]["rare_mean"]),
            "h2_deep_rate_P6": r4(full["h2_deep_rate"]["P6_mean"]),
            "h2_deep_ratio": r4(full["h2_deep_rate"]["ratio"]),
            "primary": cg(full["primary"]),
            "strict_ge2": cg(full["strict_ge2"]),
        },
        "t2308_h2_splits_residual": {name: cg(splits[name]["primary"], raw=False) for name, _ in SPLIT_SPECS},
        "t2308_h2_splits_raw_diff": {name: r4(splits[name]["primary"]["raw_diff"]) for name, _ in SPLIT_SPECS},
        "s2878_heldout_check": {
            "h1_classes": ref["h1_classes"],
            "h2_occ_rows_all_tables": sum(ref["state_cells_all"].values()),
            "h2_state_cells": len(ref["state_cells_all"]),
            "primary": cg(ref["primary"]),
            "strict_ge2": cg(ref["strict_ge2"]),
        },
    }

    if got != expected:
        for key in sorted(set(got) | set(expected)):
            if got.get(key) != expected.get(key):
                failures.append("expected mismatch on %r: got %r expected %r" % (key, got.get(key), expected.get(key)))

    # pre-registered checks from T-2315 statement and the T-2308 frozen readout
    prereg_ok = [
        ("t2308 deep rows", val_t["deep_rows"] == 572),
        ("t2308 cand rows", val_t["cand_rows_detP_ge6"] == 1505),
        ("t2308 exact cap hits", val_t["exact_cap_hits"] == 1),
        ("t2308 h1 classes", full["h1_classes"] == {"rare": 39, "P6": 71, "none": 90}),
        ("t2308 raw diff", r4(full["primary"]["raw_diff"]) == 1.1430),
        ("t2308 raw n", (full["primary"]["n_rare"], full["primary"]["n_P6"]) == (33, 68)),
        ("t2308 deep ratio", r4(full["h2_deep_rate"]["ratio"]) == 0.4125),
        ("t2308 residual diff", r4(full["primary"]["res_diff"]) == 0.5523),
        ("s2878 n", (ref["primary"]["n_rare"], ref["primary"]["n_P6"]) == (30, 63)),
        ("s2878 raw diff", r4(ref["primary"]["raw_diff"]) == 0.8518),
        ("s2878 residual diff", r4(ref["primary"]["res_diff"]) == 0.6657),
        ("s2878 strict residual diff", r4(ref["strict_ge2"]["res_diff"]) == 0.2813),
        ("s2878 strict n", ref["strict_ge2"]["n_rare"] == 10),
        ("verdict", v == "supports"),
    ]
    for name, ok in prereg_ok:
        if not ok:
            failures.append("prereg check failed: " + name)

    dt = time.time() - t0
    if dt > 120:
        failures.append("verifier took %.2f s (>120 s)" % dt)
    if failures:
        sys.stderr.write("FAIL T-2315 (%d issues, %.2f s)\n" % (len(failures), dt))
        for f in failures[:20]:
            sys.stderr.write(" - %s\n" % f)
        print(json.dumps({"status": "FAIL_T2315", "verified": False, "failures": failures[:10]}, separators=(",", ":")))
        return 1
    sys.stderr.write("PASS T-2315 verifier: T-2308 grid 572 deep / 1505 cand / 523 h2 occupied rows / 24 state cells; "
                     "res_diff +0.5523 (p2s 0.0213) -> supports; S-02878 check raw +0.8518 residual +0.6657; "
                     "expected=%d bytes (<%d); %.2f s\n" % (len(exp_raw), MAX_EXPECTED, dt))
    print(json.dumps(got, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    base = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    sys.exit(main(base))
