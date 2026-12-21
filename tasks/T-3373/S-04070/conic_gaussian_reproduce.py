"""Reproduce the two exact covariance checks for sparse conic supports."""

import json

from conic_critical_window_lower import run as direct_check
from conic_wide_covariance_check import run as inversion_check


if __name__ == "__main__":
    direct = direct_check()
    inversion = inversion_check()
    assert (direct, inversion) == (44, 40)
    print(json.dumps({"ok": True, "codegree_covariances": direct,
                      "mixed_inversion_cases": inversion}, sort_keys=True))
