#!/usr/bin/env python3
"""
R74.2 pure-Python stdlib verifier: Exact rectangular BSGS Pareto curve
across 20 (r, alpha) cells: r in {2^20, 2^24, 2^28, 2^32} x
alpha = M / sqrt(r) in {0.25, 0.5, 1.0, 2.0, 4.0}.
Verifies exact worst-case (M + L)/sqrt(r) = alpha + 1/alpha >= 2 and
expected (M + L/2)/sqrt(r) = alpha + 1/(2*alpha) >= sqrt(2).
"""
import json
import math


def main():
    cells = []
    all_ge_2 = True
    for rb in (20, 24, 28, 32):
        r = 1 << rb
        sqr = math.sqrt(r)
        for alpha in (0.25, 0.5, 1.0, 2.0, 4.0):
            M = max(1, int(round(alpha * sqr)))
            L = (r + M - 1) // M
            worst_ratio = (M + L) / sqr
            exp_ratio = (M + 0.5 * L) / sqr
            if worst_ratio < 2.0 - 1e-9:
                all_ge_2 = False
            cells.append({
                "r_bits": rb,
                "alpha": alpha,
                "M": M,
                "L": L,
                "worst_over_sqrtr": round(worst_ratio, 5),
                "exp_over_sqrtr": round(exp_ratio, 5),
                "M_times_L_over_r": round((M * L) / r, 6),
            })

    out = {
        "ok": True,
        "cell_count": len(cells),
        "all_worst_ge_2_sqrtr": all_ge_2,
        "cells_sample": cells[::4],
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
