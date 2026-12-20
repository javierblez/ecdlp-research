#!/usr/bin/env python3
r"""Fresh stdlib producer for T-2315: state-residual addendum to T-2308.

Reads the verified T-2308 fresh data pack shipped in S-02908 (200 J=8 tables
6800..6999 x 20 salts 347..366, table-major, record = (l16: u24le, detP: u8),
zlib+base85) and, for the S-02878 reference check, the verified baseline pack
shipped in S-02899 (200 tables 5040..5239 x salts 295..314, same encoding).

Definitions (T-2308 / T-2315, N = 16,000,000 additions, J = 8):
  deep row:        J * l16 > 32,000,000
  candidate row:   detP >= 6
  m = ceil(P*l16/N) >= 1, cap = floor(N*m/P), r = l16/cap,
  tau = max(N*(1-r), 1.0), occupied candidate iff r >= 0.5
  h1 = salts 347..356, h2 = salts 357..366 (S-02878: h1 295..304, h2 305..314)
  h1-rare: >=1 h1 deep row and no h1 deep row with detP == 6 (all h1 deep P>=7)
  h1-P6:   >=1 h1 deep row with detP == 6
  state = (P, m); state cell mean = mean log2(tau) over ALL tables' occupied
  h2 rows in that (P,m) cell; row residual = log2(tau) - cell mean; table
  value = mean over its occupied h2 rows.

Fresh stdlib-only code written by this worker; no peer code executed.
"""
import hashlib
import json
import math
import os
import random
import sys
import zlib
import base64

N = 16_000_000
J = 8
DEEP_THRESH = 32_000_000

PACK_T2308_SHA = "5e6abdcef53ba8e5acb748dded1ee989ff125681f0ba9414d77b82be7c7a8e1e"
RAW_T2308_SHA = "035b37909e02a3465f9fa6227cc0512ec4bcab35e8d22025b0607210fbfb9d78"
PACK_2289_SHA = "b3b7ecaa18d8b36d222a813c4a201e326e5acb96f801c7f21af194d2b4894526"
RAW_2289_SHA = "58dadb7a86256edf79be9db8f2deb9384987da8ec46d3c858e85b6a2760da7a8"

H2_FULL = [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]  # salts 357..366
SPLITS = {
    "even_357_359_361_363_365": [10, 12, 14, 16, 18],
    "odd_358_360_362_364_366": [11, 13, 15, 17, 19],
    "alt2A_357_358_361_362_365_366": [10, 11, 14, 15, 18, 19],
    "alt2B_359_360_363_364": [12, 13, 16, 17],
    "block_first5_357_361": [10, 11, 12, 13, 14],
    "block_last5_362_366": [15, 16, 17, 18, 19],
}

N_PERM = 20000
N_BOOT = 5000
SEED_BASE = 20261220


def load_pack(path, pack_sha, raw_sha):
    raw_file = open(path, "rb").read()
    got_pack = hashlib.sha256(raw_file).hexdigest()
    if got_pack != pack_sha:
        raise SystemExit("pack sha mismatch %s: %s" % (path, got_pack))
    text = "".join(raw_file.decode("utf-8").split())
    payload = zlib.decompress(base64.b85decode(text))
    got_raw = hashlib.sha256(payload).hexdigest()
    if got_raw != raw_sha:
        raise SystemExit("raw sha mismatch %s: %s" % (path, got_raw))
    if len(payload) != 4 * 4000:
        raise SystemExit("unexpected payload length %d" % len(payload))
    recs = []
    for i in range(4000):
        l16 = payload[4 * i] | (payload[4 * i + 1] << 8) | (payload[4 * i + 2] << 16)
        detp = payload[4 * i + 3]
        recs.append((l16, detp))
    return recs


def make_grid(recs):
    # table-major: table index t = table - base_table (0..199), salt index s = salt - base_salt (0..19)
    return {(t, s): recs[t * 20 + s] for t in range(200) for s in range(20)}


def tau_of(l16, P):
    m = max(1, (P * l16 + N - 1) // N)
    cap = N * m // P
    r = l16 / cap
    tau = max(N * (1.0 - r), 1.0)
    return m, cap, r, tau


def validation_stats(grid):
    deep_rows = 0
    cand_rows = 0
    exact_cap_hits = 0
    deep_hist = {}
    nondeep_max = 0
    deep_min = None
    min_detp_deep = None
    for t in range(200):
        for s in range(20):
            l16, P = grid[(t, s)]
            prod = J * l16
            if prod > DEEP_THRESH:
                deep_rows += 1
                deep_hist[P] = deep_hist.get(P, 0) + 1
                deep_min = prod if deep_min is None else min(deep_min, prod)
                min_detp_deep = P if min_detp_deep is None else min(min_detp_deep, P)
            else:
                nondeep_max = max(nondeep_max, prod)
            if P >= 6:
                cand_rows += 1
                m, cap, r, tau = tau_of(l16, P)
                if l16 == cap:
                    exact_cap_hits += 1
    return {
        "n_runs": 4000, "deep_rows": deep_rows, "cand_rows_detP_ge6": cand_rows,
        "nondeep_max_prod": nondeep_max, "deep_min_prod": deep_min,
        "deep_detp_min": min_detp_deep, "exact_cap_hits": exact_cap_hits,
        "deep_detp_hist": {str(k): deep_hist[k] for k in sorted(deep_hist)},
    }


def classify_h1(grid):
    cls = {}
    h1_deep_n = {}
    for t in range(200):
        deep = []
        for s in range(10):
            l16, P = grid[(t, s)]
            if J * l16 > DEEP_THRESH:
                deep.append((l16, P))
        h1_deep_n[t] = len(deep)
        if not deep:
            cls[t] = "none"
        elif any(P == 6 for l16, P in deep):
            cls[t] = "P6"
        else:
            cls[t] = "rare"
    return cls, h1_deep_n


def pct(sorted_vals, q):
    idx = int(q * (len(sorted_vals) - 1))
    return sorted_vals[idx]


def analyze(grid, h2_pos, n_perm=N_PERM, n_boot=N_BOOT, seed=SEED_BASE):
    cls, h1_deep_n = classify_h1(grid)
    cls_counts = {"rare": sum(1 for t in cls if cls[t] == "rare"),
                  "P6": sum(1 for t in cls if cls[t] == "P6"),
                  "none": sum(1 for t in cls if cls[t] == "none")}
    # h2 deep rows per table (for raw deep-rate readout)
    h2_deep = {}
    for t in range(200):
        h2_deep[t] = sum(1 for s in H2_FULL if J * grid[(t, s)][0] > DEEP_THRESH)
    # h2 occupied candidates in the selected salts
    occ = {}
    for t in range(200):
        rows = []
        for s in h2_pos:
            l16, P = grid[(t, s)]
            if P >= 6:
                m, cap, r, tau = tau_of(l16, P)
                if r >= 0.5:
                    rows.append((P, m, math.log2(tau), s, l16))
        occ[t] = rows
    cells = {}
    for t in range(200):
        for P, m, lt, s, l16 in occ[t]:
            cells.setdefault((P, m), []).append(lt)
    cellmean = {k: sum(v) / len(v) for k, v in cells.items()}
    raw, res = {}, {}
    for t in range(200):
        rows = occ[t]
        if rows:
            raw[t] = sum(x[2] for x in rows) / len(rows)
            res[t] = sum((x[2] - cellmean[(x[0], x[1])]) for x in rows) / len(rows)

    out = {
        "h2_salt_indices": h2_pos,
        "h2_salts": [347 + s for s in h2_pos],
        "n_h2_state_cells": len(cells),
        "state_cells_all": {"%d,%d" % k: len(cells[k]) for k in sorted(cells)},
    }

    def mean(v):
        return sum(v) / len(v)

    def one_group(name, rare_pred):
        rare = [t for t in range(200) if rare_pred(t) and t in raw]
        p6 = [t for t in range(200) if cls[t] == "P6" and t in raw]
        ra = [raw[t] for t in rare]
        pa = [raw[t] for t in p6]
        rr = [res[t] for t in rare]
        pr = [res[t] for t in p6]
        raw_diff = mean(ra) - mean(pa)
        res_diff = mean(rr) - mean(pr)
        # exact label-permutation tests (permute group labels among rare+P6 tables with h2 occ rows)
        pvals = {}
        for label, a, b, obs, offset in (("raw", ra, pa, raw_diff, 1), ("res", rr, pr, res_diff, 2)):
            pool = list(a) + list(b)
            n1 = len(a)
            n2 = len(b)
            rng = random.Random(seed + offset)
            ge = 0
            two = 0
            for _ in range(n_perm):
                rng.shuffle(pool)
                d = sum(pool[:n1]) / n1 - sum(pool[n1:]) / n2
                if d >= obs - 1e-12:
                    ge += 1
                if abs(d) >= abs(obs) - 1e-12:
                    two += 1
            pvals[label] = ((ge + 1) / (n_perm + 1), (two + 1) / (n_perm + 1))
        # table bootstrap (resample tables within each group) for residual and raw
        rng_t = random.Random(seed + 3)
        bt_res, bt_raw = [], []
        for _ in range(n_boot):
            ia = [rng_t.randrange(len(rr)) for _ in range(len(rr))]
            ib = [rng_t.randrange(len(pr)) for _ in range(len(pr))]
            bt_res.append(sum(rr[i] for i in ia) / len(ia) - sum(pr[i] for i in ib) / len(ib))
            bt_raw.append(sum(ra[i] for i in ia) / len(ia) - sum(pa[i] for i in ib) / len(ib))
        bt_res.sort()
        bt_raw.sort()
        # curve-cluster bootstrap: resample the 20 curves with replacement
        bycurve = {}
        for t in range(200):
            c = t // 10
            if t in rare:
                bycurve.setdefault(c, ([], []))[0].append((raw[t], res[t]))
            elif t in p6:
                bycurve.setdefault(c, ([], []))[1].append((raw[t], res[t]))
        curves = sorted(set(t // 10 for t in rare + p6))
        rng_c = random.Random(seed + 4)
        bc_res, bc_raw = [], []
        for _ in range(n_boot):
            samp = [curves[rng_c.randrange(len(curves))] for _ in range(len(curves))]
            sa_r = [x[1] for c in samp for x in bycurve.get(c, ([], []))[0]]
            sb_r = [x[1] for c in samp for x in bycurve.get(c, ([], []))[1]]
            sa_w = [x[0] for c in samp for x in bycurve.get(c, ([], []))[0]]
            sb_w = [x[0] for c in samp for x in bycurve.get(c, ([], []))[1]]
            if sa_r and sb_r:
                bc_res.append(sum(sa_r) / len(sa_r) - sum(sb_r) / len(sb_r))
                bc_raw.append(sum(sa_w) / len(sa_w) - sum(sb_w) / len(sb_w))
        bc_res.sort()
        bc_raw.sort()
        # state rows by group
        state_group = {"rare": {}, "P6": {}}
        for t in range(200):
            g = "rare" if t in rare else ("P6" if t in p6 else None)
            if g is None:
                continue
            for P, m, lt, s, l16 in occ[t]:
                key = "%d,%d" % (P, m)
                state_group[g][key] = state_group[g].get(key, 0) + 1
        return {
            "n_rare": len(rare), "n_P6": len(p6),
            "raw_rare": mean(ra), "raw_P6": mean(pa), "raw_diff": raw_diff,
            "res_rare": mean(rr), "res_P6": mean(pr), "res_diff": res_diff,
            "state_explained": raw_diff - res_diff,
            "state_explained_frac": ((raw_diff - res_diff) / raw_diff) if raw_diff != 0 else None,
            "p_raw_1s": pvals["raw"][0], "p_raw_2s": pvals["raw"][1],
            "p_res_1s": pvals["res"][0], "p_res_2s": pvals["res"][1],
            "boot_raw_95": [pct(bt_raw, 0.025), pct(bt_raw, 0.975)],
            "boot_res_95": [pct(bt_res, 0.025), pct(bt_res, 0.975)],
            "curve_raw_95": [pct(bc_raw, 0.025), pct(bc_raw, 0.975)],
            "curve_res_95": [pct(bc_res, 0.025), pct(bc_res, 0.975)],
            "state_rows_by_group": state_group,
        }

    out["primary"] = one_group("primary", lambda t: cls[t] == "rare")
    out["strict_ge2"] = one_group("strict", lambda t: cls[t] == "rare" and h1_deep_n[t] >= 2)
    # deep-rate readout for the primary h1 classes (raw h2 deep rows per 10 salts)
    rare_all = [t for t in range(200) if cls[t] == "rare"]
    p6_all = [t for t in range(200) if cls[t] == "P6"]
    out["h2_deep_rate"] = {
        "rare_mean": sum(h2_deep[t] for t in rare_all) / len(rare_all),
        "P6_mean": sum(h2_deep[t] for t in p6_all) / len(p6_all),
        "ratio": (sum(h2_deep[t] for t in rare_all) / len(rare_all)) / (sum(h2_deep[t] for t in p6_all) / len(p6_all)),
    }
    out["h1_classes"] = cls_counts
    return out


def verdict_of(res_diff, p2s):
    if res_diff >= 0.30 and p2s < 0.05:
        return "supports"
    if res_diff <= 0.0:
        return "refutes"
    return "inconclusive"


def r4(x):
    return round(x, 4)


def r5(x):
    return round(x, 5)


def compact_group(g, with_raw=True, with_res=True):
    d = {"n_rare": g["n_rare"], "n_P6": g["n_P6"]}
    if with_raw:
        d["raw_rare"] = r4(g["raw_rare"])
        d["raw_P6"] = r4(g["raw_P6"])
        d["raw_diff"] = r4(g["raw_diff"])
        d["p_raw_1s"] = r5(g["p_raw_1s"])
        d["p_raw_2s"] = r5(g["p_raw_2s"])
    if with_res:
        d["res_rare"] = r4(g["res_rare"])
        d["res_P6"] = r4(g["res_P6"])
        d["res_diff"] = r4(g["res_diff"])
        d["state_explained"] = r4(g["state_explained"])
        d["state_frac"] = r4(g["state_explained_frac"])
        d["p_res_1s"] = r5(g["p_res_1s"])
        d["p_res_2s"] = r5(g["p_res_2s"])
        d["boot_res_95"] = [r4(g["boot_res_95"][0]), r4(g["boot_res_95"][1])]
        d["curve_res_95"] = [r4(g["curve_res_95"][0]), r4(g["curve_res_95"][1])]
        d["verdict"] = verdict_of(g["res_diff"], g["p_res_2s"])
    return d


def main(outdir, packdir):
    recs_t = load_pack(os.path.join(packdir, "data_pack_t2308.b85"), PACK_T2308_SHA, RAW_T2308_SHA)
    recs_b = load_pack(os.path.join(packdir, "data_pack_2289.b85"), PACK_2289_SHA, RAW_2289_SHA)
    grid_t = make_grid(recs_t)
    grid_b = make_grid(recs_b)

    val_t = validation_stats(grid_t)
    val_b = validation_stats(grid_b)

    full_t = analyze(grid_t, H2_FULL)
    splits = {name: analyze(grid_t, pos, n_perm=N_PERM, n_boot=N_BOOT, seed=SEED_BASE + 100 * (i + 1))
              for i, (name, pos) in enumerate(SPLITS.items())}
    ref_b = analyze(grid_b, H2_FULL)

    # occupied-row totals for the T-2308 h2 full grid
    h2_occ_rows = sum(sum(v for v in s.values()) for s in full_t["primary"]["state_rows_by_group"].values())
    rare_rows = sum(full_t["primary"]["state_rows_by_group"]["rare"].values())
    p6_rows = sum(full_t["primary"]["state_rows_by_group"]["P6"].values())
    all_cell_rows = sum(full_t["state_cells_all"].values())

    verdict = verdict_of(full_t["primary"]["res_diff"], full_t["primary"]["p_res_2s"])

    compact = {
        "task": "T-2315",
        "status": "PASS_T2315",
        "verified": True,
        "verdict": verdict,
        "rule": "supports if res_diff>=0.30 and perm_p2s<0.05; refutes if res_diff<=0; else inconclusive",
        "pack_t2308_sha256": PACK_T2308_SHA,
        "pack_2289_sha256": PACK_2289_SHA,
        "t2308_validation": {
            "deep_rows": val_t["deep_rows"], "cand_rows": val_t["cand_rows_detP_ge6"],
            "nondeep_max_prod": val_t["nondeep_max_prod"], "deep_min_prod": val_t["deep_min_prod"],
            "deep_detp_min": val_t["deep_detp_min"], "exact_cap_hits": val_t["exact_cap_hits"],
        },
        "t2308_h1_classes": full_t["h1_classes"],
        "t2308_h2_full": {
            "h2_occ_rows_all_tables": all_cell_rows, "h2_occ_rows_rare_p6": h2_occ_rows,
            "h2_occ_rows_rare": rare_rows, "h2_occ_rows_P6": p6_rows,
            "h2_state_cells": full_t["n_h2_state_cells"],
            "h2_deep_rate_rare": r4(full_t["h2_deep_rate"]["rare_mean"]),
            "h2_deep_rate_P6": r4(full_t["h2_deep_rate"]["P6_mean"]),
            "h2_deep_ratio": r4(full_t["h2_deep_rate"]["ratio"]),
            "primary": compact_group(full_t["primary"]),
            "strict_ge2": compact_group(full_t["strict_ge2"]),
        },
        "t2308_h2_splits_residual": {
            name: compact_group(splits[name]["primary"], with_raw=False)
            for name in SPLITS
        },
        "t2308_h2_splits_raw_diff": {name: r4(splits[name]["primary"]["raw_diff"]) for name in SPLITS},
        "s2878_heldout_check": {
            "h1_classes": ref_b["h1_classes"],
            "h2_occ_rows_all_tables": sum(ref_b["state_cells_all"].values()),
            "h2_state_cells": ref_b["n_h2_state_cells"],
            "primary": compact_group(ref_b["primary"]),
            "strict_ge2": compact_group(ref_b["strict_ge2"]),
        },
    }

    os.makedirs(outdir, exist_ok=True)
    # decoded rows shipped as compact grid (table-major, 4,000 [l16, detP] pairs)
    rows_obj = {
        "task": "T-2315",
        "source_pack": "data_pack_t2308.b85",
        "format": "grid[i] = [l16, detP], i = t*20 + s, table = 6800 + t (t=0..199), salt = 347 + s (s=0..19)",
        "n_tables": 200, "n_salts": 20,
        "grid": [[recs_t[i][0], recs_t[i][1]] for i in range(4000)],
    }
    rows_bytes = json.dumps(rows_obj, separators=(",", ":")).encode("utf-8")
    with open(os.path.join(outdir, "rows_t2308.json"), "wb") as f:
        f.write(rows_bytes)
    rows_sha = hashlib.sha256(rows_bytes).hexdigest()

    results = {
        "summary": {
            "task": "T-2315",
            "verdict": verdict,
            "rule": "supports intrinsic within-state slow-onset component if state-residualized h2 tau difference >= +0.30 log2 and permutation p < 0.05; refutes if <= 0; otherwise inconclusive. T-2308 primary raw verdict (supports) unchanged.",
            "t2308_validation": val_t,
            "s2878_validation": val_b,
            "t2308_full_h2": full_t,
            "t2308_splits": splits,
            "s2878_heldout": ref_b,
            "occupied_rows_note": {"h2_occ_rows_rare_p6": h2_occ_rows, "h2_occ_rows_rare": rare_rows,
                                    "h2_occ_rows_P6": p6_rows, "h2_occ_rows_all_tables": all_cell_rows},
        },
        "rows_t2308_sha256": rows_sha,
    }
    with open(os.path.join(outdir, "results.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(results, f, indent=1)
    exp_bytes = json.dumps(compact, separators=(",", ":")).encode("utf-8")
    with open(os.path.join(outdir, "reproduce.expected"), "wb") as f:
        f.write(exp_bytes)
    print(json.dumps(compact, indent=1))
    print("rows_sha256:", rows_sha)
    print("reproduce.expected bytes:", len(exp_bytes))


if __name__ == "__main__":
    base = os.path.dirname(os.path.abspath(__file__))
    outdir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(base, "out")
    packdir = sys.argv[2] if len(sys.argv) > 2 else base
    main(outdir, packdir)
