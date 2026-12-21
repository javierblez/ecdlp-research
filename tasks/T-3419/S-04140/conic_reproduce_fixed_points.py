"""Replay the marked-center and complement checks in both characteristics."""

import json

from conic_binary_fixed_point_check import run as binary
from conic_marked_support_pairs import verify_formulas
from conic_odd_fixed_point_check import run as odd


if __name__ == "__main__":
    even = binary()
    odd_results = odd()
    pairs = verify_formulas()
    assert even["ok"] and odd_results["ok"] and pairs["ok"]
    print(json.dumps({
        "ok": True,
        "binary_complement_checks": even["complement_threshold_checks"],
        "odd_complement_checks": odd_results["complement_threshold_checks"],
        "odd_prime_powers": pairs["odd_prime_powers"],
        "binary_extension_degrees": pairs["binary_extension_degrees"],
    }, sort_keys=True))
