"""Reproduce the exact binary law on a compact selection of small fields."""

import json

from conic_binary_seven_closed import verify


if __name__ == "__main__":
    print(json.dumps(verify(max_degree=7), sort_keys=True))
