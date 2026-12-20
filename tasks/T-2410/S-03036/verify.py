#!/usr/bin/env python3
import json
from pathlib import Path
from compute import compute
from pack import decode, unpack_rows
ROOT = Path(__file__).resolve().parent

def main():
    expected_cells = json.loads(json.dumps(unpack_rows(decode((ROOT / "rows.bin.lzma.b85").read_text()))))
    expected, _ = compute()
    actual = json.loads(json.dumps(expected["cells"], sort_keys=True))
    for computed, packed in zip(actual, expected_cells):
        assert all(computed[key] == value for key, value in packed.items())
    assert len(actual) == len(expected_cells)
    summary = expected["summary"]
    published = json.loads((ROOT / "summary.json").read_text())
    assert json.loads(json.dumps(summary, sort_keys=True)) == published
    assert summary["strict_adaptive_gain_cells"] == 0
    output = {key: summary[key] for key in (
        "exact_cells", "ratio_order_changes", "mass_only_positive_regret_cells",
        "max_mass_only_regret", "strict_adaptive_gain_cells",
        "all_permutations_and_adaptive_match", "unit_cost_specialization_checked",
        "no_wall_clock_or_o_sqrt_claim")}
    output.update({"ok": True, "packed_rows_match": True, "summary_match": True})
    text = json.dumps(output, sort_keys=True)
    assert len(text) < 6000
    print(text)

if __name__ == "__main__":
    main()
