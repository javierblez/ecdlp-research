#!/usr/bin/env python3
"""Deterministic verifier for ECDLP.R1123.H2 (central-server DP conservation).

Pure standard library. Checks:
  1. Exhaustive arithmetic audit of the three-clause implication
     (storage-spacing conservation, processor-buffer floor, and
     communication-adjusted total-work floor) over a finite grid. Since every
     conclusion is monotone nondecreasing in r, it suffices to test the
     maximal admissible r = W_par^2 for each tuple.
  2. A tradeoff table for r = 1000003 showing how the central-server DP
     memory N_DP = ceil(W_par/D) and the communication-adjusted work floor
     W_tot = ceil((D+C)*sqrt(r)/D) scale with spacing D and per-DP cost C.
Final stdout line is a JSON object prefixed with ECDLP_RESULT_JSON:.
"""
import json
import math


def ceil_div(a, b):
    return (a + b - 1) // b


def audit_grid():
    checks = 0
    violations = 0
    for D in range(1, 5):               # D >= 1
        for M in range(0, 7):
            for N in range(0, 7):
                for C in range(0, 4):
                    for Wpar in range(0, 17):
                        r = Wpar * Wpar     # maximal admissible r
                        for Wtot in range(0, 33):
                            if Wpar > D * N:
                                continue
                            if M * D > Wpar:
                                continue
                            if Wpar + C * N > Wtot:
                                continue
                            checks += 1
                            c1 = r <= (D * N) ** 2
                            c2 = M <= N
                            c3 = (D + C) ** 2 * r <= (D * Wtot) ** 2
                            if not (c1 and c2 and c3):
                                violations += 1
    return checks, violations


def tradeoff_table():
    r = 1000003  # prime search-space order for illustration
    root = math.isqrt(r)
    if root * root < r:
        root += 1
    Wpar = root
    rows = []
    for D in (1, 2, 4, 8, 16):
        N = ceil_div(Wpar, D)
        for C in (0, 1, 2, 4):
            # Hypotheses of H2 with the minimal admissible W_tot.
            Wtot = Wpar + C * N
            ok = ((r <= Wpar * Wpar) and (Wpar <= D * N)
                  and (1 * D <= Wpar)
                  and (Wpar + C * N <= Wtot)
                  and (r <= (D * N) ** 2)
                  and (1 <= N)
                  and ((D + C) ** 2 * r <= (D * Wtot) ** 2))
            rows.append({
                "D": D, "C": C, "N_DP": N, "W_par": Wpar,
                "W_tot": Wtot, "tight_ok": ok,
            })
    return rows


def main():
    checks, violations = audit_grid()
    rows = tradeoff_table()
    tight_ok = all(row["tight_ok"] for row in rows)
    ok = violations == 0 and tight_ok
    result = {
        "ok": ok,
        "grid_checks": checks,
        "violations": violations,
        "tradeoff_rows_ok": tight_ok,
        "sample_r": 1000003,
        "min_N_DP_at_D16_C4": next(
            row["N_DP"] for row in rows if row["D"] == 16 and row["C"] == 4),
        "min_W_tot_at_D16_C4": next(
            row["W_tot"] for row in rows if row["D"] == 16 and row["C"] == 4),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
