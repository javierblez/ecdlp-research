#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R121.1 (Shoup GGM query pair-count bound)."""
import json


def main():
    checks = 0
    for q in range(0, 500):
        pairs = q * (q - 1) // 2
        assert 2 * pairs == q * (q - 1)
        assert q * (q - 1) <= q * q
        checks += 1
    print(json.dumps({"step": "R121.1", "q_checked": checks, "all_pair_bounds_ok": True}, indent=2))


if __name__ == "__main__":
    main()
