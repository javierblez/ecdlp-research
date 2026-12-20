#!/usr/bin/env python3
import json
from pathlib import Path
import time
from compute import compute_all
from pack import encode, pack_adaptive, pack_rows

ROOT = Path(__file__).resolve().parent
start = time.monotonic()
rows, adaptive, summary = compute_all()
summary["generation_seconds"] = time.monotonic() - start
(ROOT / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
(ROOT / "rows.bin.gz.b85").write_text(encode(pack_rows(rows)))
(ROOT / "adaptive.bin.gz.b85").write_text(encode(pack_adaptive(adaptive)))
print(json.dumps({k: summary[k] for k in (
    "allocation_rows", "adaptive_game_tree_rows", "allocation_switches",
    "positive_unweighted_cost_regret_rows", "max_unweighted_cost_regret",
    "adaptive_strict_gain_rows", "max_adaptive_gain_over_collision_allocation",
    "independent_slow_allocation_checks", "independent_bruteforce_adaptive_checks",
    "generation_seconds")}, indent=2))
