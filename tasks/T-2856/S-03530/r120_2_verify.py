#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R120.2 (BSGS space-time AM-GM lower bound)."""
import json
import math


def main():
    orders = [1009, 4093, 16381, 65521, 262139, 1048573]
    checks = 0
    for r in orders:
        s_opt = math.isqrt(r)
        for mult in (0.25, 0.5, 1.0, 2.0, 4.0):
            S = max(1, int(s_opt * mult))
            T = (r + S - 1) // S
            assert S * T >= r
            assert 4 * r <= (S + T) ** 2
            assert r // S <= T
            checks += 1
    print(json.dumps({"step": "R120.2", "orders_tested": len(orders), "pareto_checks": checks, "all_am_gm_verified": True}, indent=2))


if __name__ == "__main__":
    main()
