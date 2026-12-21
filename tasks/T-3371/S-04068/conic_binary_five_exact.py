"""Exact raw count for five concurrence centers in characteristic two."""

import argparse
import json

from conic_binary_divisor_intersections import correction_tables
from conic_binary_five_trace import trace


def five_center_count(m):
    """Unordered seven-point supports with exactly five distinct centers."""
    if m < 3:
        raise ValueError("the seven-label experiment requires q=2^m with m>=3")
    q = 2**m
    mass = (7 * q - 18 - 10 * (m % 2 == 0) - 30 * (m % 3 == 0)
            - 98 * (m % 4 == 0) + 270 * (m % 5 == 0) - 2 * trace(m))
    count, remainder = divmod(q * (q * q - 1) * mass, 20)
    assert not remainder and count >= 0
    return count


def verify():
    from conic_profile_root_census import root_census
    expected = {
        "same_cycle": {5: 450},
        "different_shared": {1: -5, 2: -4, 3: -24, 4: -44, 5: 110},
        "different_four_cycle": {},
        "different_long_path": {1: -13, 2: -2, 3: -18, 4: -76, 5: 140},
    }
    assert {name: row["corrections"].get(5, {})
            for name, row in correction_tables().items()} == expected
    degrees = list(range(3, 10))
    counts = {}
    for m in degrees:
        profiles, _ = root_census(2**m)
        raw = sum(v for row, v in profiles.items() if sum(row) == 5)
        assert raw == five_center_count(m), (m, raw, five_center_count(m))
        counts[2**m] = raw
    return {"ok": True, "fields": list(counts), "count_q16": counts[16],
            "count_q32": counts[32]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int)
    args = parser.parse_args()
    if args.degree is None:
        data = verify()
    else:
        data = {"ok": True, "q": 2**args.degree, "count": five_center_count(args.degree)}
    print(json.dumps(data, sort_keys=True))


if __name__ == "__main__":
    main()
