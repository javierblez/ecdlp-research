#!/usr/bin/env python3
"""Recompute and verify every T-2389 row in under 120 seconds (stdlib only)."""
import json
from pathlib import Path
from compute import compute_all
from pack import decode, unpack_adaptive, unpack_rows

ROOT = Path(__file__).resolve().parent

def main():
    expected_rows = unpack_rows(decode((ROOT / "rows.bin.gz.b85").read_text()))
    expected_adaptive = unpack_adaptive(decode((ROOT / "adaptive.bin.gz.b85").read_text()))
    rows, adaptive, summary = compute_all()
    packed_match = (len(rows) == len(expected_rows) and len(adaptive) == len(expected_adaptive) and
                    all((r["cost"], r["q"], r["success_num"]) == packed
                        for r, packed in zip(rows, expected_rows)) and
                    all(r["adaptive_num"] == packed for r, packed in zip(adaptive, expected_adaptive)))
    published = json.loads((ROOT / "summary.json").read_text())
    published.pop("generation_seconds", None)
    canonical = json.loads(json.dumps(summary, sort_keys=True))
    summary_match = canonical == published
    assert packed_match, "packed row mismatch"
    assert summary_match, "published summary mismatch"
    output = {
        "ok": True,
        "packed_rows_match": True,
        "summary_match": True,
        "allocation_rows": len(rows),
        "adaptive_game_tree_rows": len(adaptive),
        "independent_slow_allocation_checks": summary["independent_slow_allocation_checks"],
        "independent_bruteforce_adaptive_checks": summary["independent_bruteforce_adaptive_checks"],
        "r60_anchor_count": len(summary["r60_anchors"]),
        "allocation_switches": summary["allocation_switches"],
        "positive_unweighted_cost_regret_rows": summary["positive_unweighted_cost_regret_rows"],
        "max_unweighted_cost_regret": summary["max_unweighted_cost_regret"],
        "adaptive_strict_gain_rows": summary["adaptive_strict_gain_rows"],
        "max_adaptive_gain_over_collision_allocation": summary["max_adaptive_gain_over_collision_allocation"],
        "adaptive_strict_gain_over_bsgs_rows": summary["adaptive_strict_gain_over_bsgs_rows"],
        "all_results_exact_rational": True,
    }
    print(json.dumps(output, sort_keys=True))

if __name__ == "__main__":
    main()
