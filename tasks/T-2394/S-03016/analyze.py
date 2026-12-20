#!/usr/bin/env python3
"""Curve-cluster analysis of the multi-atom calibration rows."""
import json
import math
from pathlib import Path
import random

WIDTHS = (20, 24, 28, 32)
MASSES = (2, 4, 8)

def quantile(values, q):
    pos = q * (len(values) - 1)
    lo = int(pos)
    hi = min(lo + 1, len(values) - 1)
    return values[lo] + (values[hi] - values[lo]) * (pos - lo)

def interval(values):
    values.sort()
    return [quantile(values, .025), quantile(values, .975)]

def ols(points):
    n = len(points)
    mx = sum(x for x, _ in points) / n
    my = sum(y for _, y in points) / n
    den = sum((x - mx) ** 2 for x, _ in points)
    return sum((x - mx) * (y - my) for x, y in points) / den

def compute(curves, weights, rows, draws=4000):
    by_cell = {}
    for row in rows:
        by_cell.setdefault((row["curve"], row["m"]), []).append(row)
    cells = {}
    for (ci, m), group in sorted(by_cell.items()):
        curve = curves[ci]
        r = curve["r"]
        counts = weights[f"{ci}:{m}"]
        assert len(group) >= 200
        sqrt_r = math.sqrt(r)
        atom_expected = sum((i + 1) * counts[i] / r for i in range(m))
        tailmass = 1 - sum(counts) / r
        tail = [row for row in group if row["atom"] < 0]
        work = [row["checks"] + row["adds_hybrid"] for row in group]
        cells[ci, m] = {
            "curve": ci, "m": m, "bits": curve["bits"], "n": len(group),
            "sqrt_r": sqrt_r, "atom_expected": atom_expected, "tailmass": tailmass,
            "measured_work": sum(work) / len(work),
            "uniform_work": sum(row["adds_uniform"] for row in group) / len(group),
            "tail_count": len(tail),
            "tail_work_sum": sum(row["checks"] + row["adds_hybrid"] for row in tail),
            "tail_norm_sum": sum((row["checks"] + row["adds_hybrid"]) / sqrt_r for row in tail),
            "tail_adds_mean": sum(row["adds_hybrid"] for row in tail) / len(tail),
            "uniform_tail_adds_mean": sum(row["adds_uniform"] for row in tail) / len(tail),
            "atom_count": len(group) - len(tail),
        }
    selected = list(range(len(curves)))
    def sample(indices):
        indices = [key for ci in indices for key in cells if key[0] == ci]
        c = sum(cells[key]["tail_norm_sum"] for key in indices) / sum(cells[key]["tail_count"] for key in indices)
        ratios = {}
        paired_ratios = {}
        for bits in WIDTHS:
            for m in MASSES:
                keys = [key for key in indices if cells[key]["bits"] == bits and cells[key]["m"] == m]
                n = sum(cells[key]["n"] for key in keys)
                measured = sum(cells[key]["measured_work"] * cells[key]["n"] for key in keys) / n
                predicted = sum((cells[key]["atom_expected"] + cells[key]["tailmass"] * c * cells[key]["sqrt_r"]) * cells[key]["n"] for key in keys) / n
                ratios[f"{bits}:{m}"] = measured / predicted
                paired_predicted = sum((cells[key]["atom_expected"] + cells[key]["tailmass"] *
                    (cells[key]["m"] + cells[key]["uniform_tail_adds_mean"])) * cells[key]["n"] for key in keys) / n
                paired_ratios[f"{bits}:{m}"] = measured / paired_predicted
        slopes = {"pooled": ols([(math.log(curves[key[0]]["r"]), math.log(cells[key]["tail_adds_mean"])) for key in indices])}
        for m in MASSES:
            slopes[str(m)] = ols([(math.log(curves[key[0]]["r"]), math.log(cells[key]["tail_adds_mean"])) for key in indices if key[1] == m])
        baseline = {}
        for m in MASSES:
            keys = [key for key in indices if key[1] == m]
            baseline[str(m)] = (sum(cells[key]["measured_work"] * cells[key]["n"] for key in keys) /
                                sum(cells[key]["uniform_work"] * cells[key]["n"] for key in keys))
        return c, ratios, paired_ratios, slopes, baseline
    c0, point_pooled_ratios, point_ratios, point_slopes, point_baseline = sample(selected)
    boot_c = []
    boot_pooled_ratios = {key: [] for key in point_pooled_ratios}
    boot_ratios, boot_slopes, boot_baseline = {key: [] for key in point_ratios}, {key: [] for key in point_slopes}, {key: [] for key in point_baseline}
    rng = random.Random(239420261220)
    for _ in range(draws):
        indices = []
        for bits in WIDTHS:
            pool = [i for i in selected if curves[i]["bits"] == bits]
            indices.extend(pool[rng.randrange(len(pool))] for _ in pool)
        c, pooled_ratios, ratios, slopes, baseline = sample(indices)
        boot_c.append(c)
        for key in boot_pooled_ratios:
            boot_pooled_ratios[key].append(pooled_ratios[key])
        for key in boot_ratios:
            boot_ratios[key].append(ratios[key])
        for key in boot_baseline:
            boot_baseline[key].append(baseline[key])
        for key in boot_slopes:
            boot_slopes[key].append(slopes[key])
    # Nested cluster/trial bootstrap for the paired prediction: resample both
    # curves and the secrets within each selected curve-cell.
    nested_rng = random.Random(239420261221)
    nested = {key: [] for key in point_ratios}
    nested["pooled"] = []
    work_arrays = {key: [row["checks"] + row["adds_hybrid"] for row in by_cell[key]] for key in by_cell}
    uniform_arrays = {key: [row["adds_uniform"] for row in by_cell[key]] for key in by_cell}
    tail_arrays = {key: [row["atom"] < 0 for row in by_cell[key]] for key in by_cell}
    for _ in range(2000):
        sampled = []
        for bits in WIDTHS:
            pool = [i for i in selected if curves[i]["bits"] == bits]
            sampled.extend(pool[nested_rng.randrange(len(pool))] for _ in pool)
        expanded = [key for ci in sampled for key in cells if key[0] == ci]
        estimates = {}
        for key in expanded:
            n = len(work_arrays[key])
            indices2 = [nested_rng.randrange(n) for _ in range(n)]
            measured = sum(work_arrays[key][j] for j in indices2) / n
            tail_indices = [j for j in indices2 if tail_arrays[key][j]]
            baseline_tail = sum(uniform_arrays[key][j] for j in tail_indices) / len(tail_indices)
            predicted = cells[key]["atom_expected"] + cells[key]["tailmass"] * (cells[key]["m"] + baseline_tail)
            estimates[key] = measured, predicted
        for bits in WIDTHS:
            for m in MASSES:
                keys = [key for key in expanded if cells[key]["bits"] == bits and cells[key]["m"] == m]
                measured = sum(estimates[key][0] for key in keys) / len(keys)
                predicted = sum(estimates[key][1] for key in keys) / len(keys)
                nested[f"{bits}:{m}"].append(measured / predicted)
        measured_all = sum(value[0] for value in estimates.values()) / len(estimates)
        predicted_all = sum(value[1] for value in estimates.values()) / len(estimates)
        nested["pooled"].append(measured_all / predicted_all)
    ratio_output = {key: {"point": point_ratios[key], "ci95": interval(nested[key]),
                          "familywise_12_ci95": [quantile(sorted(nested[key]), 0.05 / 24),
                                                 quantile(sorted(nested[key]), 1 - 0.05 / 24)]}
                    for key in point_ratios}
    pooled_point = sum(cells[key]["measured_work"] for key in cells) / len(cells)
    pooled_prediction = sum(cells[key]["atom_expected"] + cells[key]["tailmass"] *
                            (cells[key]["m"] + cells[key]["uniform_tail_adds_mean"]) for key in cells) / len(cells)
    pooled_ratio_output = {key: {"point": point_pooled_ratios[key], "ci95": interval(boot_pooled_ratios[key])} for key in point_pooled_ratios}
    slope_output = {key: {"point": point_slopes[key], "ci95": interval(boot_slopes[key])} for key in point_slopes}
    baseline_output = {key: {"hybrid_over_uniform": point_baseline[key], "ci95": interval(boot_baseline[key])} for key in point_baseline}
    cell_output = []
    for key in cells:
        cell = dict(cells[key])
        cell["pooled_c_predicted_work"] = cell["atom_expected"] + cell["tailmass"] * c0 * cell["sqrt_r"]
        cell["paired_predicted_work"] = cell["atom_expected"] + cell["tailmass"] * (cell["m"] + cell["uniform_tail_adds_mean"])
        cell_output.append(cell)
    trial_counts = sorted(set(len(group) for group in by_cell.values()))
    assert len(trial_counts) == 1
    return {
        "schema": "t2394-analysis-v1",
        "rows": len(rows),
        "curves": len(curves),
        "trials_per_cell": trial_counts[0],
        "residual_work_coefficient": {"point": c0, "ci95": interval(boot_c)},
        "prediction_ratio_by_width_and_m": ratio_output,
        "prediction_model": "c is estimated independently from the paired uniform-rho arm on identical tail targets, including all failed atom checks; nested curve/trial bootstrap includes atom-frequency sampling uncertainty",
        "prediction_all_cis_contain_one": all(v["ci95"][0] <= 1 <= v["ci95"][1] for v in ratio_output.values()),
        "prediction_nominal_cells_passing": sum(v["ci95"][0] <= 1 <= v["ci95"][1] for v in ratio_output.values()),
        "prediction_familywise_all_cis_contain_one": all(v["familywise_12_ci95"][0] <= 1 <= v["familywise_12_ci95"][1] for v in ratio_output.values()),
        "pooled_prediction": {"point": pooled_point / pooled_prediction, "ci95": interval(nested["pooled"])},
        "pooled_c_prediction_sensitivity": pooled_ratio_output,
        "pooled_c_prediction_all_cis_contain_one": all(v["ci95"][0] <= 1 <= v["ci95"][1] for v in pooled_ratio_output.values()),
        "tail_log_log_slopes": slope_output,
        "tail_slope_cis_within_registered_band": all(v["ci95"][0] >= .42 and v["ci95"][1] <= .58 for v in slope_output.values()),
        "tail_slope_points_within_registered_band": all(.42 <= v["point"] <= .58 for v in slope_output.values()),
        "hybrid_over_uniform": baseline_output,
        "cells": cell_output,
        "bootstrap": {"draws": draws, "cluster": "curve, stratified by bit width", "seed": 239420261220,
                      "paired_prediction_nested_draws": 2000, "paired_prediction_nested_seed": 239420261221},
    }

if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    curves = json.loads((root / "curves.json").read_text())["curves"]
    weights = json.loads((root / "weights.json").read_text())
    from pack import decode, unpack_ec
    rows = unpack_ec(decode((root / "rows.bin.lzma.b85").read_text()), curves, weights)
    result = compute(curves, weights, rows)
    (root / "analysis.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: result[k] for k in ("prediction_all_cis_contain_one", "prediction_nominal_cells_passing", "prediction_familywise_all_cis_contain_one", "pooled_prediction", "tail_slope_cis_within_registered_band", "tail_slope_points_within_registered_band", "tail_log_log_slopes", "hybrid_over_uniform")}, indent=2))
