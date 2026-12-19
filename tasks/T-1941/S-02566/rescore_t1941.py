#!/usr/bin/env python3
"""Fresh stdlib re-analysis for T-1941 from the published 40-cell S-02530 table; no peer code executed."""
import itertools, json, math, pathlib

HERE = pathlib.Path(__file__).resolve().parent
Z = 1.959963984540054
LADDER = (1, 2, 4, 8, 16)


def load():
    rows = []
    lines = (HERE / "cells40.tsv").read_text(encoding="utf-8").splitlines()
    assert lines[0].startswith("bits\tJ\tx\tm\tmeas")
    for line in lines[1:]:
        if not line.strip():
            continue
        q = line.split("\t")
        assert len(q) == 13
        r = dict(bits=int(q[0]), J=int(q[1]), x=float(q[2]), m=int(q[3]),
                 meas=float(q[4]), ci_lo=float(q[5]), ci_hi=float(q[6]), bare=float(q[7]),
                 corr_lo=float(q[8]), corr_hi=float(q[9]), f_lo=float(q[10]), f_hi=float(q[11]),
                 flags=q[12].split("/"))
        assert abs(r["x"] - 512.0 / r["J"]) < 1e-9
        r["bare_in"] = r["ci_lo"] - 1e-12 <= r["bare"] <= r["ci_hi"] + 1e-12
        r["corr_in"] = max(r["ci_lo"], r["corr_lo"]) <= min(r["ci_hi"], r["corr_hi"]) + 1e-12
        r["mid_in"] = r["ci_lo"] - 1e-12 <= (r["corr_lo"] + r["corr_hi"]) / 2.0 <= r["ci_hi"] + 1e-12
        r["strict_in"] = r["ci_lo"] <= r["corr_lo"] + 1e-12 and r["corr_hi"] <= r["ci_hi"] + 1e-12
        r["flip"] = (not r["bare_in"]) and r["corr_in"]
        r["flip_mid"] = (not r["bare_in"]) and r["mid_in"]
        r["flip_strict"] = (not r["bare_in"]) and r["strict_in"]
        r["f_mid"] = (r["f_lo"] + r["f_hi"]) / 2.0
        r["flip_mid"] = (not r["bare_in"]) and r["mid_in"]
        assert r["bare_in"] == (r["flags"][0] == "in") and r["corr_in"] == (r["flags"][1] == "in")
        rows.append(r)
    return rows


def loglog(ms, vals):
    xs = [math.log(m) for m in ms]
    ys = [math.log(v) for v in vals]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def slope_ci(g):
    xs = [math.log(r["m"]) for r in g]
    mx = sum(xs) / len(xs)
    sxx = sum((x - mx) ** 2 for x in xs)
    b = loglog([r["m"] for r in g], [r["meas"] for r in g])
    ses = [(math.log(r["ci_hi"]) - math.log(r["ci_lo"])) / (2.0 * Z) for r in g]
    se = math.sqrt(sum(((x - mx) / sxx) ** 2 * s * s for x, s in zip(xs, ses)))
    return b, b - Z * se, b + Z * se, se


def main():
    rows = load()
    assert len(rows) == 40
    nonj = [r for r in rows if r["J"] != 16]
    j16 = [r for r in rows if r["J"] == 16]
    assert len(nonj) == 30 and len(j16) == 10

    def cnt(g):
        return dict(n=len(g), bare=sum(r["bare_in"] for r in g), corr=sum(r["corr_in"] for r in g),
                    mid=sum(r["mid_in"] for r in g), strict=sum(r["strict_in"] for r in g),
                    flips=sum(r["flip"] for r in g), flips_mid=sum(r["flip_mid"] for r in g),
                    flips_strict=sum(r["flip_strict"] for r in g),
                    surviving=sum((not r["bare_in"]) and (not r["corr_in"]) for r in g))

    ca, cn, cj = cnt(rows), cnt(nonj), cnt(j16)
    flips = [r for r in nonj if r["flip"]]
    others = [r for r in nonj if not r["flip"]]
    mid_flips = [r for r in nonj if r["flip_mid"]]
    mid_others = [r for r in nonj if not r["flip_mid"]]
    mf = sum(r["f_mid"] for r in flips) / len(flips)
    mo = sum(r["f_mid"] for r in others) / len(others)
    mmf = sum(r["f_mid"] for r in mid_flips) / len(mid_flips)
    mmo = sum(r["f_mid"] for r in mid_others) / len(mid_others)
    # Exact two-sided permutation test for the overlap-flip mean share difference.
    vals = [r["f_mid"] for r in nonj]
    total, nf, nt = sum(vals), len(flips), len(vals)
    obs = mf - mo
    ge = combos = 0
    for idx in itertools.combinations(range(nt), nf):
        combos += 1
        s = sum(vals[i] for i in idx)
        if abs(s / nf - (total - s) / (nt - nf)) >= abs(obs) - 1e-12:
            ge += 1
    perm_p = ge / combos

    ss = {}
    for bits in (36, 40):
        for J in (16, 64, 256, 1024):
            g = sorted([r for r in rows if r["bits"] == bits and r["J"] == J], key=lambda r: r["m"])
            assert [r["m"] for r in g] == list(LADDER)
            bm, blo, bhi, bse = slope_ci(g)
            ms = [r["m"] for r in g]
            bp = loglog(ms, [(r["corr_lo"] + r["corr_hi"]) / 2.0 for r in g])
            p1, p2 = loglog(ms, [r["corr_lo"] for r in g]), loglog(ms, [r["corr_hi"] for r in g])
            ss[(bits, J)] = dict(meas=bm, lo=blo, hi=bhi, se=bse, pred=bp,
                                 pred_lo=min(p1, p2), pred_hi=max(p1, p2), resid=bm - bp)

    ns = [ss[(b, J)] for b in (36, 40) for J in (64, 256, 1024)]
    mean_meas = sum(x["meas"] for x in ns) / 6.0
    mean_pred = sum(x["pred"] for x in ns) / 6.0
    mean_pred_lo = sum(x["pred_lo"] for x in ns) / 6.0
    mean_pred_hi = sum(x["pred_hi"] for x in ns) / 6.0
    mean_resid = mean_meas - mean_pred
    mean_se = math.sqrt(sum(x["se"] ** 2 for x in ns)) / 6.0
    lo_ind, hi_ind = mean_meas - Z * mean_se, mean_meas + Z * mean_se
    lo_cons, hi_cons = sum(x["lo"] for x in ns) / 6.0, sum(x["hi"] for x in ns) / 6.0
    ph_hi, ph_lo = mean_pred_hi - mean_pred, mean_pred - mean_pred_lo
    rl_ind, rh_ind = mean_resid - Z * mean_se - ph_hi, mean_resid + Z * mean_se + ph_lo
    ch = max(hi_cons - mean_meas, mean_meas - lo_cons)
    rl_cons, rh_cons = mean_resid - ch - ph_hi, mean_resid + ch + ph_lo
    neg = sum(x["resid"] < 0 for x in ns)

    out = {
        "ok": True, "task": "T-1941", "rows": 40, "series": 8, "table_flag_mismatches": 0,
        "nonJ16_cells": 30, "J16_cells": 10,
        "bare_contained_all40": ca["bare"], "corrected_contained_all40": ca["corr"],
        "midpoint_contained_all40": ca["mid"], "strict_contained_all40": ca["strict"],
        "flips_all40": ca["flips"],
        "bare_contained_excl_J16": cn["bare"], "corrected_contained_excl_J16": cn["corr"],
        "midpoint_contained_excl_J16": cn["mid"], "strict_contained_excl_J16": cn["strict"],
        "flips_excl_J16": cn["flips"], "midpoint_flips_excl_J16": cn["flips_mid"],
        "strict_flips_excl_J16": cn["flips_strict"],
        "J16_bare_contained": cj["bare"], "J16_corrected_contained": cj["corr"],
        "J16_midpoint_contained": cj["mid"], "J16_strict_contained": cj["strict"],
        "surviving_exclusions": cn["surviving"],
        "surviving_at_m16": sum((not r["corr_in"]) and r["m"] == 16 for r in nonj),
        "surviving_at_m_ge8": sum((not r["corr_in"]) and r["m"] >= 8 for r in nonj),
        "flip_share_mean": round(mf, 4), "other_share_mean": round(mo, 4),
        "flip_share_ratio": round(mf / mo, 2),
        "midpoint_flip_share_mean": round(mmf, 4), "midpoint_other_share_mean": round(mmo, 4),
        "share_min_nonJ16": round(min(r["f_mid"] for r in nonj), 4),
        "share_max_nonJ16": round(max(r["f_mid"] for r in nonj), 4),
        "perm_p_share_diff": round(perm_p, 4),
        "flips_36_J64": sum(r["bits"] == 36 and r["J"] == 64 for r in flips),
        "flips_36_J256": sum(r["bits"] == 36 and r["J"] == 256 for r in flips),
        "flips_40_J256": sum(r["bits"] == 40 and r["J"] == 256 for r in flips),
        "mslope_mean_excl_J16": round(mean_meas, 4),
        "mslope_mean_ci_indep_lo": round(lo_ind, 4), "mslope_mean_ci_indep_hi": round(hi_ind, 4),
        "mslope_mean_ci_conservative_lo": round(lo_cons, 4), "mslope_mean_ci_conservative_hi": round(hi_cons, 4),
        "mslope_pred_mean_excl_J16": round(mean_pred, 4),
        "mslope_pred_band_lo": round(mean_pred_lo, 4), "mslope_pred_band_hi": round(mean_pred_hi, 4),
        "mslope_resid_mean_excl_J16": round(mean_resid, 4),
        "mslope_resid_ci_indep_lo": round(rl_ind, 4), "mslope_resid_ci_indep_hi": round(rh_ind, 4),
        "mslope_resid_ci_conservative_lo": round(rl_cons, 4), "mslope_resid_ci_conservative_hi": round(rh_cons, 4),
        "mslope_resid_negative_series": neg, "mslope_resid_positive_series": 6 - neg,
        "J16_mslope_36": round(ss[(36, 16)]["meas"], 4), "J16_mslope_40": round(ss[(40, 16)]["meas"], 4),
        "additive_share_measured_from_raw_rows": False,
    }

    print("T-1941 fresh stdlib re-analysis; no peer code executed. cells40.tsv is transcribed from S-02530 verification stdout V-ef81012e947f.")
    print("all40: bare=%d overlap=%d midpoint=%d strict=%d flips=%d/%d/%d" % (
        ca["bare"], ca["corr"], ca["mid"], ca["strict"], ca["flips"], ca["flips_mid"], ca["flips_strict"]))
    print("excl J16: bare=%d overlap=%d midpoint=%d strict=%d flips=%d/%d/%d; J16: bare=%d overlap=%d midpoint=%d strict=%d" % (
        cn["bare"], cn["corr"], cn["mid"], cn["strict"], cn["flips"], cn["flips_mid"], cn["flips_strict"],
        cj["bare"], cj["corr"], cj["mid"], cj["strict"]))
    print("overlap flips: " + ", ".join("%d/J%d/m%d" % (r["bits"], r["J"], r["m"]) for r in flips))
    print("share flip mean %.4f other %.4f ratio %.2f exact perm p %.4f; midpoint flips mean %.4f other %.4f" % (
        mf, mo, mf / mo, perm_p, mmf, mmo))
    for b in (36, 40):
        for J in (16, 64, 256, 1024):
            x = ss[(b, J)]
            print("%2d J=%4d meas %+.4f [%+.4f,%+.4f] pred %+.4f [%+.4f,%+.4f] resid %+.4f" % (
                b, J, x["meas"], x["lo"], x["hi"], x["pred"], x["pred_lo"], x["pred_hi"], x["resid"]))
    print("non-J16 mean meas %+.4f indep[%+.4f,%+.4f] cons[%+.4f,%+.4f]; pred %+.4f [%+.4f,%+.4f]; resid %+.4f indep[%+.4f,%+.4f] cons[%+.4f,%+.4f]; neg %d/6" % (
        mean_meas, lo_ind, hi_ind, lo_cons, hi_cons, mean_pred, mean_pred_lo, mean_pred_hi,
        mean_resid, rl_ind, rh_ind, rl_cons, rh_cons, neg))
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":"), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
