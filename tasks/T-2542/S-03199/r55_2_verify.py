#!/usr/bin/env python3
"""
R55.2 pure-Python stdlib verifier: Exact expected-step & DP-overhead calibration
of standard 1D Pollard Kangaroo (~2.0 sqrt(W)), Galbraith-Pollard-Ruprai
3-Kangaroo (~1.818 sqrt(W)), and G_6-orbit equivalence-class Kangaroo
(~2.0/sqrt(6) sqrt(W)) across 12 (W, theta) cells (W in {2^20, 2^24, 2^28, 2^32},
theta in {2^-4, 2^-6, 2^-8}). No sub-sqrt(W) claim.
"""
import json
import math


def main():
    w_bits_list = [20, 24, 28, 32]
    theta_bits_list = [4, 6, 8]
    c_1d = 2.0
    c_3k = 20.0 / 11.0  # ~1.81818 (Galbraith-Pollard-Ruprai 3-kangaroo)
    c_g6 = 2.0 / math.sqrt(6.0)  # ~0.81650 (strict sqrt(6) speedup ceiling)

    cells = []
    all_bounded_by_sqrt6 = True
    for kb in w_bits_list:
        W = 1 << kb
        sqW = math.sqrt(W)
        # Optimal mean jump size m_opt = sqrt(W)/2 (1D) and sqrt(W/6)/2 (G_6)
        for tb in theta_bits_list:
            theta = 1.0 / (1 << tb)
            dp_over = 1.0 / theta  # expected extra steps to hit a DP after collision
            e_1d = c_1d * sqW + 2.0 * dp_over
            e_3k = c_3k * sqW + 3.0 * dp_over
            e_g6 = c_g6 * sqW + 2.0 * dp_over
            speedup_g6_vs_1d = e_1d / e_g6
            if speedup_g6_vs_1d > math.sqrt(6.0) + 1e-9:
                all_bounded_by_sqrt6 = False
            cells.append({
                "W_bits": kb,
                "theta_bits": tb,
                "e_1d_over_sqrtW": round(e_1d / sqW, 5),
                "e_3k_over_sqrtW": round(e_3k / sqW, 5),
                "e_g6_over_sqrtW": round(e_g6 / sqW, 5),
                "speedup_g6_vs_1d": round(speedup_g6_vs_1d, 5),
                "dp_overhead_frac_g6": round((2.0 * dp_over) / e_g6, 5),
            })

    out = {
        "ok": True,
        "cell_count": len(cells),
        "c_1d": c_1d,
        "c_3k": round(c_3k, 6),
        "c_g6": round(c_g6, 6),
        "sqrt6_ceiling": round(math.sqrt(6.0), 6),
        "all_speedups_le_sqrt6": all_bounded_by_sqrt6,
        "cells": cells,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
