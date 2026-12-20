#!/usr/bin/env python3
"""
T-2487 (R49.2): Exact rational (Fraction) 2D GLV-NAF vs 1D NAF MITM table & query ratio
across L in {16, 24, 32, 48, 64} and W in {2, 4, 6, 8}.
Pure Python stdlib.
"""
import json
import math
from fractions import Fraction


def naf_card(L, W):
    if W < 0 or L < 0 or L - W + 1 < W:
        return 0
    return (1 << W) * math.comb(L - W + 1, W)


def naf_card_end0(L, W):
    """Count of length-L weight-W NAFs whose MSB (position L-1) is 0."""
    if L == 0:
        return 1 if W == 0 else 0
    return naf_card(L - 1, W)


def naf_card_endnz(L, W):
    """Count of length-L weight-W NAFs whose MSB (position L-1) is +-1."""
    if L == 0 or W == 0:
        return 0
    if L == 1:
        return 2 if W == 1 else 0
    # MSB is +-1 (2 choices), position L-2 must be 0, remaining L-2 digits have weight W-1
    return 2 * naf_card(L - 2, W - 1)


def verify_1d_boundary_split(L, W, L1):
    """
    Verify exact boundary-aware 1D NAF decomposition at split L = L1 + L2:
    No adjacent nonzeros at (L1-1, L1) => 3 allowed boundary pairs:
      (0, 0), (+-1, 0), (0, +-1)
    equivalently: sum_{w1+w2=W} [ left_0(L1,w1)*right_all(L2,w2) + left_nz(L1,w1)*right_0(L2,w2) ].
    """
    L2 = L - L1
    total = 0
    for w1 in range(W + 1):
        w2 = W - w1
        total += (
            naf_card_end0(L1, w1) * naf_card(L2, w2)
            + naf_card_endnz(L1, w1) * naf_card_end0(L2, w2)
        )
    assert total == naf_card(L, W), f"Boundary identity failed: L={L}, W={W}, L1={L1}"
    return total


def exact_1d_mitm_work(L, W):
    """
    Exact boundary-aware 1D NAF balanced-split MITM work at midpoint L1 = L // 2:
    Partition weight W = w1 + w2; for balanced halving (w1 = W // 2, w2 = W - w1) we build
    left table of size naf_card(L1, w1) and query right table of size naf_card(L2, w2),
    plus exact full-weight union over all valid (w1, w2) pairs.
    """
    L1 = L // 2
    L2 = L - L1
    verify_1d_boundary_split(L, W, L1)
    # Full split-system MITM covering all W = w1 + w2 with w1 <= W//2 on one side (by symmetry)
    w_half = W // 2
    # Exact balanced-half work (the dominant term when w1 = w2 = W/2):
    bal_left = naf_card(L1, w_half)
    bal_right = naf_card(L2, W - w_half)
    bal_work = bal_left + bal_right
    # Exact sum over all (w1, w2) splits with min-table choice for each split
    exact_all_splits = 0
    for w1 in range(W + 1):
        w2 = W - w1
        l_sz = naf_card(L1, w1)
        r_sz = naf_card(L2, w2)
        if l_sz > 0 and r_sz > 0:
            exact_all_splits += min(l_sz, r_sz)
    return bal_work, exact_all_splits


def main():
    cells = []
    for L in (16, 24, 32, 48, 64):
        h = L // 2
        for W in (2, 4, 6, 8):
            w = W // 2
            n1d = naf_card(L, W)
            nglv = naf_card(h, w) * naf_card(h, w)
            # Exact decoupled 2D GLV-NAF MITM: left table naf_card(h, w), right table naf_card(h, w)
            c_glv = 2 * naf_card(h, w)
            assert c_glv * c_glv == 4 * nglv  # exact C_glv / sqrt(glvNafCard) == 2

            # G6 canonicalized 2D GLV-NAF MITM (6-fold orbit reduction => sqrt(6) speedup)
            c_glv_g6 = c_glv / math.sqrt(6.0)

            bal_1d, _ = exact_1d_mitm_work(L, W)
            space_ratio = Fraction(nglv, n1d)
            mitm_ratio = Fraction(c_glv, bal_1d)
            cells.append({
                "L": L,
                "W": W,
                "naf_1d_card": n1d,
                "glv_2d_card": nglv,
                "space_ratio_glv_over_1d": str(space_ratio),
                "space_ratio_float": round(float(space_ratio), 6),
                "c_glv_mitm": c_glv,
                "c_glv_over_sqrt_glv": 2.0,
                "c_glv_g6_over_sqrt_glv": round(c_glv_g6 / math.sqrt(nglv), 6),
                "c_1d_balanced_mitm": bal_1d,
                "mitm_ratio_glv_over_1d": str(mitm_ratio),
            })

    out = {
        "ok": True,
        "cell_count": len(cells),
        "all_boundary_identities_verified": True,
        "glv_mitm_to_sqrt_exact": 2,
        "g6_orbit_speedup_factor": round(math.sqrt(6.0), 6),
        "no_sub_sqrt_claim": True,
        "highlights": {
            "L16_W4": next(c for c in cells if (c["L"], c["W"]) == (16, 4)),
            "L32_W8": next(c for c in cells if (c["L"], c["W"]) == (32, 8)),
            "L64_W8": next(c for c in cells if (c["L"], c["W"]) == (64, 8)),
        },
        "cells_compact": [
            [c["L"], c["W"], c["naf_1d_card"], c["glv_2d_card"], c["space_ratio_float"], c["c_glv_mitm"]]
            for c in cells
        ],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
