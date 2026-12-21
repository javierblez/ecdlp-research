"""Check arithmetic degree laws for abstract equal-degree isogeny walks.

Each edge of an ell-isogeny walk is assigned degree ell. This checks the
degree arithmetic, without asserting that such edges exist on a given curve.
"""

import json


ELLS = (2, 3, 5, 7)
MAX_DEPTH = 12


def chain_degree(ell, depth):
    degree = 1
    for _ in range(depth):
        degree *= ell
    return degree


def verify():
    composed_pairs = 0
    ordered_pairs = 0
    strict_pairs = 0
    largest_degree = 0

    for ell in ELLS:
        for a in range(MAX_DEPTH + 1):
            degree_a = chain_degree(ell, a)
            assert degree_a == pow(ell, a)

            for b in range(MAX_DEPTH + 1):
                degree_b = chain_degree(ell, b)
                concatenated_degree = chain_degree(ell, a + b)

                assert concatenated_degree == degree_a * degree_b
                assert concatenated_degree == pow(ell, a + b)
                composed_pairs += 1
                largest_degree = max(largest_degree, concatenated_degree)

                if a <= b:
                    assert degree_a <= degree_b
                    ordered_pairs += 1
                    if a < b:
                        assert degree_a < degree_b
                        strict_pairs += 1

    return {
        "ok": True,
        "ell_values": list(ELLS),
        "depth_range": [0, MAX_DEPTH],
        "composition_pairs_checked": composed_pairs,
        "ordered_pairs_checked": ordered_pairs,
        "strict_pairs_checked": strict_pairs,
        "max_degree_checked": str(largest_degree),
        "scope": "degree arithmetic only; isogeny existence not asserted",
    }


if __name__ == "__main__":
    print(json.dumps(verify(), separators=(",", ":")))
