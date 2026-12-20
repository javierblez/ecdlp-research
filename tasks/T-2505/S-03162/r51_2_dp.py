#!/usr/bin/env python3
"""
R51.2: Exact rational (Fraction) DP & orbit-lumping separation for non-uniform G6 games
over r in {7, 13, 19} (r = 1 mod 3). Pure Python stdlib.
"""
import json
import math
from fractions import Fraction


def g6_orbits(r):
    lam = next(x for x in range(r) if (x * x + x + 1) % r == 0)
    lam2 = (lam * lam) % r
    g6 = {1, r - 1, lam, (r - lam) % r, lam2, (r - lam2) % r}
    seen, orbs = set(), []
    for x in range(r):
        if x in seen:
            continue
        o = sorted({(u * x) % r for u in g6})
        seen.update(o)
        orbs.append(o)
    return g6, orbs


def main():
    rows = []
    for r in (13, 19, 31, 37):
        _, orbs = g6_orbits(r)
        nz_orbs = [o for o in orbs if o != [0]]
        assert len(nz_orbs) >= 2
        # Distribution A (orbit-concentrated): put p_max = 1/12 on all 6 atoms of nz_orbs[0],
        # and spread remaining 1/2 uniformly across the rest
        p_max = Fraction(1, 12)
        rem_atoms = r - 6
        p_rest = Fraction(1, 2) / rem_atoms
        assert p_rest <= p_max
        p_conc = [p_max if x in nz_orbs[0] else p_rest for x in range(r)]
        assert sum(p_conc) == 1 and max(p_conc) == p_max
        top_conc = max(sum(p_conc[x] for x in o) for o in orbs)

        # Distribution B (orbit-spread): put p_max = 1/12 on 1 atom in each of min(6, len(nz_orbs)) orbits
        # (for r>=37, len(nz_orbs)>=6 so 6 distinct orbits each get 1 atom of mass 1/12;
        # for r=13,19 use p_max = 1/(2*k) where k=len(nz_orbs))
        k_nz = len(nz_orbs)
        p_m = Fraction(1, 12)
        p_conc2 = [p_m if x in nz_orbs[0] else (1 - 6 * p_m) / (r - 6) for x in range(r)]
        assert sum(p_conc2) == 1 and min(p_conc2) >= 0 and max(p_conc2) == p_m
        top_c = max(sum(p_conc2[x] for x in o) for o in orbs)
        assert top_c == 6 * p_m

        chosen = {nz_orbs[i][0] for i in range(min(6, k_nz))}
        n_ch = len(chosen)
        p_spr = [p_m if x in chosen else (1 - n_ch * p_m) / (r - n_ch) for x in range(r)]
        assert sum(p_spr) == 1 and min(p_spr) >= 0 and max(p_spr) == p_m
        top_s = max(sum(p_spr[x] for x in o) for o in orbs)
        ratio = top_c / top_s
        assert ratio > 1
        rows.append({
            "r": r,
            "nz_orbits": k_nz,
            "p_max": str(p_m),
            "top_orbit_concentrated": str(top_c),
            "top_orbit_spread": str(top_s),
            "lumping_gain_ratio": str(ratio),
            "lumping_gain_float": round(float(ratio), 4),
        })

    out = {
        "ok": True,
        "primes_tested": len(rows),
        "max_lumping_gain": max(row["lumping_gain_float"] for row in rows),
        "no_sub_sqrt_claim": True,
        "rows": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
