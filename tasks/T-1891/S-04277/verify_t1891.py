#!/usr/bin/env python3
"""Recompute T-1891 medians and fold savings from timing.json."""
import json
import statistics

rows = json.load(open("timing.json"))
assert len(rows) == 18
by = {}
for row in rows:
    assert row["n"] == 10000000
    assert row["lam2"] == (row["lam"] * row["lam"]) % row["p"]
    assert pow(row["lam"], 3, row["p"]) == 1 and row["lam"] != 1
    assert len(row["reps"]) == 5
    assert abs(statistics.median(row["reps"]) - row["ns_median"]) < 1e-9
    by[(row["k"], row["kind"], row["fold"])] = row["ns_median"]

savings = {}
for k in (32, 44, 52):
    pm = by[(k, "pm", 1)]
    mont = by[(k, "mont", 1)]
    savings[str(k)] = 1.0 - pm / mont
    assert savings[str(k)] >= 0.10

print(json.dumps({"ok": True, "fold_savings": savings, "energy_measured": False}))
