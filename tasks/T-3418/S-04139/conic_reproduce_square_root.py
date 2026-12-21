"""Replay the exact checks for the square-root-window fluctuation laws."""

import json

from conic_nested_arrivals_check import run as nested
from conic_sqrt_fluctuations_check import run as square_root


if __name__ == "__main__":
    dense = square_root((256,))
    path = nested()
    assert dense["ok"] and path["ok"]
    print(json.dumps({
        "ok": True,
        "exact_projective_comparisons": dense["exact_projective_comparisons"],
        "nested_covariances": path["nested_covariances"],
        "mixed_witness_cases": path["mixed_witness_cases"],
    }, sort_keys=True))
