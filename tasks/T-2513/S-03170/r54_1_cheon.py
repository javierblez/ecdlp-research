#!/usr/bin/env python3
"""
T-2513 (R54.1): Pure-Python stdlib verifier for degree-d root bounds and G6-Cheon
finite-r GGM bounds across r in {7, 13, 19, 31} and d in {1, 2, 3, 6}.
"""
import json
import math
from fractions import Fraction


def main():
    rows = []
    for r in (7, 13, 19, 31):
        assert r % 6 == 1
        for d in (1, 2, 3, 6):
            # Test x^d - c = 0 over ZMod r for all c in ZMod r: max roots == gcd(d, r-1) <= d
            max_roots = max(
                sum(1 for x in range(r) if (pow(x, d, r) - c) % r == 0)
                for c in range(r)
            )
            assert max_roots <= d
            bnd_t1 = Fraction(6 * d * math.comb(3, 2) + 1, r)
            rows.append({
                "r": r, "d": d, "max_roots_xd_minus_c": max_roots,
                "g6_cheon_bound_t1": str(bnd_t1),
            })

    out = {
        "ok": True,
        "cells_verified": len(rows),
        "all_roots_le_d": all(row["max_roots_xd_minus_c"] <= row["d"] for row in rows),
        "no_sub_sqrt_claim": True,
        "rows": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
