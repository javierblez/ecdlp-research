#!/usr/bin/env python3
"""
T-2508 (R52.2): Exact rational (Fraction) G6 multi-curve query-allocation optimizer
across coprime r = 1 mod 3 prime tuples (m in {2, 3, 4}) and total budgets T in 0..12.
Pure Python stdlib.
"""
import json
import math
from fractions import Fraction


def single_bound(r, t, mult=6):
    return min(Fraction(1, 1), Fraction(mult * math.comb(t + 2, 2) + 1, r))


def opt_allocation(primes, T, mult=6):
    """Exact DP over m curves maximizing prod_i single_bound(r_i, t_i, mult) s.t. sum t_i = T."""
    m = len(primes)
    # dp[i][b] = (best_prob_Fraction, alloc_tuple)
    dp = {0: (Fraction(1, 1), ())}
    for r in primes:
        nxt = {}
        for used, (prob, alloc) in dp.items():
            for ti in range(T - used + 1):
                nb = used + ti
                cand = prob * single_bound(r, ti, mult)
                if nb not in nxt or cand > nxt[nb][0]:
                    nxt[nb] = (cand, alloc + (ti,))
        dp = nxt
    return dp[T]


def main():
    tuples = [
        (7, 13),
        (13, 31),
        (7, 13, 19),
        (13, 19, 37),
        (7, 13, 19, 31),
        (13, 19, 31, 43),
    ]
    rows = []
    all_g6_ge_gen = True
    for tup in tuples:
        for T in (2, 4, 6, 8, 12):
            p_g6, a_g6 = opt_allocation(tup, T, mult=6)
            p_gen, a_gen = opt_allocation(tup, T, mult=1)
            if p_g6 < p_gen:
                all_g6_ge_gen = False
            gain = p_g6 / p_gen
            rows.append({
                "primes": list(tup),
                "T": T,
                "opt_alloc_g6": list(a_g6),
                "p_opt_g6": str(p_g6),
                "p_opt_generic": str(p_gen),
                "g6_over_generic": round(float(gain), 4),
            })

    out = {
        "ok": all_g6_ge_gen,
        "tuples_tested": len(tuples),
        "cells_computed": len(rows),
        "all_g6_ge_generic": all_g6_ge_gen,
        "max_g6_gain": max(r["g6_over_generic"] for r in rows),
        "no_sub_sqrt_claim": True,
        "highlights": [r for r in rows if r["T"] in (4, 8)],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
