#!/usr/bin/env python3
import json
import math
from pathlib import Path
import random

def quantile(v, q):
    pos = q * (len(v) - 1)
    lo = int(pos)
    hi = min(lo + 1, len(v) - 1)
    return v[lo] + (v[hi] - v[lo]) * (pos - lo)

def interval(values):
    values.sort()
    return [quantile(values, .025), quantile(values, .975)]

def ols(points):
    mx = sum(x for x, _ in points) / len(points)
    my = sum(y for _, y in points) / len(points)
    den = sum((x - mx) ** 2 for x, _ in points)
    return sum((x - mx) * (y - my) for x, y in points) / den

def compute(curves, rows, draws=4000):
    by_curve = {i: [r for r in rows if r["curve"] == i] for i in range(len(curves))}
    def sample(indices):
        output = {}
        for h in (4, 8):
            keys = [i for i in indices if curves[i]["h"] == h]
            full = sum(sum(r["adds_full"] for r in by_curve[i]) for i in keys)
            ph = sum(sum(r["adds_ph"] for r in by_curve[i]) for i in keys)
            slope_full = ols([(math.log(curves[i]["r"]), math.log(sum(r["adds_full"] for r in by_curve[i]) / len(by_curve[i]))) for i in keys])
            slope_ph = ols([(math.log(curves[i]["r"]), math.log(sum(r["adds_ph"] for r in by_curve[i]) / len(by_curve[i]))) for i in keys])
            output[h] = {"ratio": full / ph, "slope_full": slope_full, "slope_ph": slope_ph}
        return output
    selected = list(range(len(curves)))
    point = sample(selected)
    boots = {h: {key: [] for key in ("ratio", "slope_full", "slope_ph")} for h in (4, 8)}
    rng = random.Random(240220261220)
    for _ in range(draws):
        indices = []
        for h in (4, 8):
            pool = [i for i in selected if curves[i]["h"] == h]
            indices.extend(pool[rng.randrange(len(pool))] for _ in pool)
        result = sample(indices)
        for h in boots:
            for key in boots[h]:
                boots[h][key].append(result[h][key])
    result = {"schema": "t2402-ec-analysis-v1", "pairs": len(rows), "trials_per_curve": 100,
              "bootstrap": {"draws": draws, "cluster": "curve", "seed": 240220261220}}
    for h in (4, 8):
        result[str(h)] = {
            "target_ratio": math.sqrt(h),
            "ratio_full_over_ph": point[h]["ratio"],
            "ratio_ci95": interval(boots[h]["ratio"]),
            "slope_full": point[h]["slope_full"], "slope_full_ci95": interval(boots[h]["slope_full"]),
            "slope_ph": point[h]["slope_ph"], "slope_ph_ci95": interval(boots[h]["slope_ph"]),
        }
        result[str(h)]["ratio_target_in_ci"] = result[str(h)]["ratio_ci95"][0] <= math.sqrt(h) <= result[str(h)]["ratio_ci95"][1]
        result[str(h)]["slopes_in_0_42_0_58"] = all(.42 <= result[str(h)][key] <= .58 and
            result[str(h)][key + "_ci95"][0] >= .42 and result[str(h)][key + "_ci95"][1] <= .58
            for key in ("slope_full", "slope_ph"))
    result["all_ratio_targets_in_ci"] = all(result[str(h)]["ratio_target_in_ci"] for h in (4, 8))
    result["all_slopes_in_band"] = all(result[str(h)]["slopes_in_0_42_0_58"] for h in (4, 8))
    return result

if __name__ == "__main__":
    import csv
    root = Path(__file__).resolve().parent
    curves = json.loads((root / "curves.json").read_text())["curves"]
    rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader((root / "rows.csv").open())]
    result = compute(curves, rows)
    (root / "ec_analysis.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2))
