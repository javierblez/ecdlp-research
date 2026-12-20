#!/usr/bin/env python3
"""Independent stdlib verification for T-2394; no peer code is executed."""
import json
import math
from pathlib import Path
from analyze import compute as analyze_compute
from curvegen import is_prime, mul
from dp import compute as dp_compute
from pack import decode, unpack_dp, unpack_ec

ROOT = Path(__file__).resolve().parent

def main():
    curves = json.loads((ROOT / "curves.json").read_text())["curves"]
    weights = json.loads((ROOT / "weights.json").read_text())
    rows = unpack_ec(decode((ROOT / "rows.bin.lzma.b85").read_text()), curves, weights)
    assert len(curves) == 12 and len(rows) == 36000
    for cv in curves:
        p, r, a, b = cv["p"], cv["r"], cv["a"], cv["b"]
        P = cv["Px"], cv["Py"]
        assert is_prime(p) and is_prime(r)
        assert p.bit_length() == r.bit_length() == cv["bits"]
        assert (r - (p + 1)) ** 2 <= 4 * p
        assert (4 * a ** 3 + 27 * b ** 2) % p != 0
        assert (P[1] * P[1] - P[0] ** 3 - a * P[0] - b) % p == 0
        assert mul(r, P, p) is None
    cells = {}
    scalar_checks = 0
    for row in rows:
        cv = curves[row["curve"]]
        p, r, m = cv["p"], cv["r"], row["m"]
        counts = weights[f"{row['curve']}:{m}"]
        assert len(counts) == m and all(counts[i] == counts[0] // (i + 1) for i in range(m))
        assert all(counts[i] >= counts[i + 1] for i in range(m - 1)) and sum(counts) < r
        assert 1 <= row["n"] < r and row["trial"] < 1000
        assert row["ok_hybrid"] == row["ok_uniform"] == 1
        assert row["k_hybrid"] == row["k_uniform"] == row["n"]
        P = cv["Px"], cv["Py"]
        Q = mul(row["n"], P, p)
        assert Q is not None and (Q[1] * Q[1] - Q[0] ** 3 - cv["a"] * Q[0] - cv["b"]) % p == 0
        assert mul(row["k_hybrid"], P, p) == Q
        assert mul(row["k_uniform"], P, p) == Q
        scalar_checks += 2
        atom = row["atom"]
        if atom >= 0:
            assert atom < m and row["n"] == atom + 1 and row["checks"] == atom + 1
            assert row["adds_hybrid"] == row["setup_hybrid"] == 0
        else:
            assert row["n"] > m and row["checks"] == m
            assert row["adds_hybrid"] == row["adds_uniform"] > 0
            assert row["setup_hybrid"] == row["setup_uniform"] > 0
        cells.setdefault((row["curve"], m), set()).add(row["trial"])
    assert len(cells) == 36 and all(len(trials) == 1000 for trials in cells.values())

    packed_dp = unpack_dp(decode((ROOT / "dp.bin.lzma.b85").read_text()))
    expected_dp = dp_compute()
    assert len(packed_dp) == len(expected_dp) == 2505
    for packed, expected in zip(packed_dp, expected_dp):
        assert packed["r"] == expected["r"] and packed["m"] == expected["m"]
        assert packed["residual"] == int(expected["residual"])
        assert packed["counts"] == expected["counts"]
        assert packed["cost_num"] == int(expected["descending_cost"].split("/")[0])
        assert packed["order"] == expected["adaptive_order_one_based"]

    analysis = analyze_compute(curves, weights, rows)
    published = json.loads(decode((ROOT / "analysis.json.lzma.b85").read_text()))
    analysis_match = analysis == published
    assert analysis_match
    assert analysis["tail_slope_cis_within_registered_band"]
    assert analysis["prediction_familywise_all_cis_contain_one"]
    pooled = analysis["pooled_prediction"]
    assert pooled["ci95"][0] <= 1 <= pooled["ci95"][1]
    output = {
        "ok": True,
        "curves_certified": len(curves),
        "ec_rows": len(rows),
        "trials_per_cell": 1000,
        "cells": len(cells),
        "scalar_verifications": scalar_checks,
        "dp_cells": len(packed_dp),
        "dp_mismatches": 0,
        "analysis_match": analysis_match,
        "tail_slope_pooled": analysis["tail_log_log_slopes"]["pooled"]["point"],
        "tail_slope_cis_within_band": True,
        "prediction_nominal_cells_passing": analysis["prediction_nominal_cells_passing"],
        "prediction_familywise_all_pass": True,
        "pooled_prediction_ci": pooled["ci95"],
        "hybrid_over_uniform_m2": analysis["hybrid_over_uniform"]["2"]["hybrid_over_uniform"],
        "hybrid_over_uniform_m4": analysis["hybrid_over_uniform"]["4"]["hybrid_over_uniform"],
        "hybrid_over_uniform_m8": analysis["hybrid_over_uniform"]["8"]["hybrid_over_uniform"],
    }
    text = json.dumps(output, sort_keys=True)
    assert len(text) < 6000
    print(text)

if __name__ == "__main__":
    main()
