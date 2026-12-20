#!/usr/bin/env python3
import csv
import json
from pathlib import Path
from dp import compute
from pack import encode, pack_dp, pack_ec

ROOT = Path(__file__).resolve().parent
int_fields = ["curve", "m", "trial", "atom", "n", "k_hybrid", "k_uniform", "checks",
              "adds_hybrid", "adds_uniform", "setup_hybrid", "setup_uniform",
              "ok_hybrid", "ok_uniform"]
rows = []
with (ROOT / "rows.csv").open() as source:
    for raw in csv.DictReader(source):
        row = {k: int(raw[k]) for k in int_fields}
        row["weights"] = tuple(int(x) for x in raw["weights"].split(";"))
        rows.append(row)
rows.sort(key=lambda r: (r["curve"], r["m"], r["trial"]))
weights = {}
for r in rows:
    key = f"{r['curve']}:{r['m']}"
    assert key not in weights or weights[key] == r["weights"]
    weights[key] = r["weights"]
(ROOT / "rows.bin.lzma.b85").write_text(encode(pack_ec(rows)))
(ROOT / "weights.json").write_text(json.dumps(weights, sort_keys=True) + "\n")
dp_rows = compute()
(ROOT / "dp.bin.lzma.b85").write_text(encode(pack_dp(dp_rows)))
print(json.dumps({"ec_rows": len(rows), "weight_cells": len(weights), "dp_rows": len(dp_rows)}))
