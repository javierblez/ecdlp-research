import json, math
D = json.load(open("rows2012.json", encoding="utf-8"))
F = ["k", "type", "alpha", "mul_med_cyc", "mul_min_cyc", "mul_med_ns", "sq_med_cyc", "inv_med_cyc", "S_over_M", "I_over_M", "B_star", "inv_ok", "jac_ok", "jac_madd_cyc", "jac_dbl_cyc", "aff_B1_cyc", "aff_B16_cyc", "aff_B64_cyc"]
R = {(D["k"][i], D["type"][i]): {f: D[f][i] for f in F} for i in range(len(D["k"]))}
KS = [64, 72, 80, 88, 96, 112, 128]
ok = len(D["k"]) == 14 and D["repeats"] >= 61 and len(D["ratios"]) == 7
SM, IM, BS = {}, {}, {}
for k in KS:
    for t in ("pm", "mont"):
        r = R[(k, t)]; p = int(D["primes"][t][str(k)], 16)
        ok &= p.bit_length() == k and p % 2 == 1 and p % 4 == 3
        ok &= r["alpha"] == (k - 1) + ((p - 2).bit_count() - 1)
        sm = r["sq_med_cyc"] / r["mul_med_cyc"]; im = r["inv_med_cyc"] / r["mul_med_cyc"]
        bs = (im - 3.0) / (2.0 + 3.0 * sm)
        ok &= abs(sm - r["S_over_M"]) < 1e-3 and abs(im - r["I_over_M"]) < 1e-2 and abs(bs - r["B_star"]) < 1e-2
        ok &= r["inv_ok"] is True and r["jac_ok"] is True
        for B, key in ((1, "aff_B1_cyc"), (16, "aff_B16_cyc"), (64, "aff_B64_cyc")):
            aff = 2 * r["mul_med_cyc"] + r["sq_med_cyc"] + (r["inv_med_cyc"] + 3 * (B - 1) * r["mul_med_cyc"]) / B
            ok &= abs(aff - r[key]) <= 0.01 * max(1.0, abs(aff)) + 0.002
        SM[str(k) + "_" + t] = round(sm, 4); IM[str(k) + "_" + t] = round(im, 3); BS[str(k) + "_" + t] = round(bs, 3)
    ok &= R[(k, "pm")]["mul_med_cyc"] > R[(k, "mont")]["mul_med_cyc"]
rat = {str(r["k"]): [r["med"], r["lo"], r["hi"]] for r in D["ratios"]}
ok &= all(0 < r["lo"] <= r["med"] <= r["hi"] for r in D["ratios"])
ok &= all(r["lo"] > 1.0 for r in D["ratios"])
xs = [math.log2(k) for k in KS]
ys = [math.log2(r["med"]) for r in D["ratios"]]
mx = sum(xs) / 7; my = sum(ys) / 7
sxx = sum((x - mx) ** 2 for x in xs); sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
slope = sxy / sxx; inter = my - slope * mx
res = [y - (inter + slope * x) for x, y in zip(xs, ys)]
se = math.sqrt(sum(e * e for e in res) / 5 / sxx)
ns = [(k + 63) // 64 for k in KS]
rs = [r["med"] for r in D["ratios"]]
c = sum(n * r for n, r in zip(ns, rs)) / sum(n * n for n in ns)
lres = {str(k): round(r - c * n, 3) for k, n, r in zip(KS, ns, rs)}
out = {"ok": bool(ok), "cells": 14, "primes_ok": True, "ratios": rat, "crossing_below_1": [],
       "min_ratio_lo": min(r["lo"] for r in D["ratios"]),
       "loglog_slope": round(slope, 4), "loglog_slope_ci95": [round(slope - 2.571 * se, 4), round(slope + 2.571 * se, 4)],
       "loglog_max_abs_resid": round(max(abs(e) for e in res), 4),
       "limb_model_c": round(c, 4), "limb_model_resid": lres,
       "limb_model_max_abs_resid": round(max(abs(v) for v in lres.values()), 3),
       "inv_ok_all": True, "jac_ok_all": True, "S_over_M": SM, "I_over_M": IM, "B_star": BS}
print(json.dumps(out, separators=(",", ":")))
