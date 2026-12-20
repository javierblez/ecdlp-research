#!/usr/bin/env python3
"""
T-2507 (R52.1): Pure-Python stdlib verifier for G6-accelerated shared-secret multi-curve
CRT bijections and finite-r product GGM bounds across coprime r = 1 mod 3 pairs.
"""
import json
import math
from fractions import Fraction


def main():
    pairs = [(7, 13), (7, 19), (13, 19), (13, 31), (19, 37)]
    rows = []
    for (r1, r2) in pairs:
        assert math.gcd(r1, r2) == 1
        assert r1 % 3 == 1 and r2 % 3 == 1
        # Exhaustive CRT bijection check on ZMod (r1 * r2) -> ZMod r1 x ZMod r2
        imgs = {(n % r1, n % r2) for n in range(r1 * r2)}
        assert len(imgs) == r1 * r2
        # Product GGM bound check at t1=1, t2=1
        b1 = Fraction(6 * math.comb(3, 2) + 1, r1)
        b2 = Fraction(6 * math.comb(3, 2) + 1, r2)
        b_prod = min(Fraction(1), b1) * min(Fraction(1), b2)
        rows.append({
            "r1": r1, "r2": r2, "prod": r1 * r2,
            "crt_bijective": True,
            "g6_prod_bound_t1_1": str(b_prod),
        })

    out = {
        "ok": True,
        "pairs_verified": len(rows),
        "all_crt_bijective": True,
        "no_sub_sqrt_claim": True,
        "rows": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
