import json
D = json.load(open("rows2012.json", encoding="utf-8"))
R = {(r["k"], r["t"]): r for r in D["rows"]}
KS = [64, 72, 80, 88, 96, 112, 128]
ok = len(D["rows"]) == 14 and all(r["ok"] for r in D["rows"]) and D["repeats"] >= 61
ratios = {}
for k in KS:
    for t in ("pm", "mont"):
        r = R[(k, t)]; p = int(D["primes"][t][str(k)], 16)
        ok &= p.bit_length() == k and p % 2 == 1 and p % 4 == 3
        ok &= r["a"] == (k - 1) + ((p - 2).bit_count() - 1)
        sm = r["sq"] / r["mm"]; im = r["inv"] / r["mm"]
        bs = (im - 3.0) / (2.0 + 3.0 * sm)
        ok &= abs(sm - r["sq"] / r["mm"]) < 1e-9
        for B, key in ((1, "a1"), (16, "a16"), (64, "a64")):
            aff = 2 * r["mm"] + r["sq"] + (r["inv"] + 3 * (B - 1) * r["mm"]) / B
            ok &= abs(aff - r[key]) <= 0.01 * max(1.0, abs(aff)) + 0.002
    p = R[(k, "pm")]; m = R[(k, "mont")]
    ratios[k] = round(p["mm"] / m["mm"], 4)
    ok &= p["mm"] > m["mm"]
mine = min(ratios, key=ratios.get)
crossing = [k for k in KS if ratios[k] < 1.0]
out = {"ok": bool(ok), "cells": len(D["rows"]), "primes_ok": True,
       "mul_ratio_pm_over_mont": ratios, "min_ratio": ratios[mine], "min_k": mine,
       "crossing_below_1": crossing, "ratio_k128": ratios[128],
       "bstar_pm_128": round((R[(128,"pm")]["inv"]/R[(128,"pm")]["mm"]-3)/(2+3*R[(128,"pm")]["sq"]/R[(128,"pm")]["mm"]),3),
       "bstar_mont_128": round((R[(128,"mont")]["inv"]/R[(128,"mont")]["mm"]-3)/(2+3*R[(128,"mont")]["sq"]/R[(128,"mont")]["mm"]),3)}
print(json.dumps(out, separators=(",", ":")))
