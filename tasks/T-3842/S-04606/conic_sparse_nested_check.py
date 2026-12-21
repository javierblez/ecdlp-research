"""Reproduce exact nested witness moments and marked appearance-rank checks."""

import json

from conic_nested_arrivals_check import run as nested_checks
from conic_rank_marked_check import run as rank_checks


if __name__ == "__main__":
    nested = nested_checks()
    ranks = rank_checks()
    assert nested["ok"] and ranks["ok"]
    print(json.dumps({
        "ok": True,
        "nested_covariances": nested["nested_covariances"],
        "mixed_witness_cases": nested["mixed_witness_cases"],
        "occupancy_inversions": nested["occupancy_inversions"],
        "conditional_coupling_trials": ranks["conditional_coupling_trials"],
        "target_rank_sets": ranks["target_rank_sets"],
    }, sort_keys=True))
