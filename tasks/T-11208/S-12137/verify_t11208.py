#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11208 (ECDLP.R1143.H2).

Checks multi-kangaroo / Gaudry-Schost distinguished-point conservation:
given 4*W <= c_gs*W_tot^2 and W_tot + P_proc*D <= W_dp, both
4*W + c_gs*(P_proc*D)^2 <= c_gs*W_dp^2 and 4*W <= c_gs*W_dp^2 hold.
Also checks the sum-of-squares inequality a^2+b^2 <= (a+b)^2.
Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import random


def h2(W, c, Wtot, P, D, Wdp):
    if not (4 * W <= c * Wtot * Wtot and Wtot + P * D <= Wdp):
        return True, False
    return (4 * W + c * (P * D) ** 2 <= c * Wdp * Wdp
            and 4 * W <= c * Wdp * Wdp), True


def main():
    grid = grid_ok = nontrivial = 0
    for c in range(0, 4):
        for P in range(0, 4):
            for D in range(0, 5):
                for Wtot in range(0, 6):
                    minWdp = Wtot + P * D
                    maxW = (c * Wtot * Wtot) // 4
                    for extra in (0, 1, 2):
                        Wdp = minWdp + extra
                        for W in range(0, maxW + 1):
                            ok, active = h2(W, c, Wtot, P, D, Wdp)
                            grid += 1
                            if ok:
                                grid_ok += 1
                            if active:
                                nontrivial += 1
    rng = random.Random(114302)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        P = rng.randint(0, 1000)
        D = rng.randint(0, 1000)
        Wtot = rng.randint(0, 1000)
        Wdp = Wtot + P * D + rng.randint(0, 1000)
        maxW = (c * Wtot * Wtot) // 4
        W = rng.randint(0, maxW + 5) if maxW + 5 > 0 else 0
        ok, active = h2(W, c, Wtot, P, D, Wdp)
        rnd += 1
        if ok:
            rnd_ok += 1
        if active:
            rnd_active += 1
    sq = sq_ok = 0
    for a in range(0, 80):
        for b in range(0, 80):
            sq += 1
            if a * a + b * b <= (a + b) ** 2:
                sq_ok += 1
    # Non-trivial cases with chained inequality for cross-check.
    chain = chain_ok = 0
    for c in range(1, 5):
        for P in range(0, 4):
            for D in range(1, 5):
                Wtot = 5
                Wdp = Wtot + P * D
                W = (c * Wtot * Wtot) // 4
                lhs = 4 * W + c * (P * D) ** 2
                rhs = c * Wdp * Wdp
                chain += 1
                if lhs <= rhs and 4 * W <= rhs:
                    chain_ok += 1
    out = {
        "task": "T-11208",
        "ok": (grid == grid_ok and rnd == rnd_ok and sq == sq_ok
               and chain == chain_ok),
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": nontrivial,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "sumsq_cases_checked": sq,
        "sumsq_cases_passed": sq_ok,
        "tight_chain_cases_checked": chain,
        "tight_chain_cases_passed": chain_ok,
    }
    print("T-11208 R1143.H2 distinguished-point conservation verifier")
    print(f"grid={grid}/{grid_ok} nontrivial={nontrivial} "
          f"random={rnd}/{rnd_ok} sumsq={sq}/{sq_ok} "
          f"chain={chain}/{chain_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
