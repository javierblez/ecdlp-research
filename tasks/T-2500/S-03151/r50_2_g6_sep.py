#!/usr/bin/env python3
"""
T-2500 (R50.2): Exact rational (Fraction) G6-orbit target-target vs target-generator
collision separation across r in {7, 13, 19} (r = 1 mod 3) and m in {2, 3}.
Pure Python stdlib.
"""
import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction


def r50_1_bound(r, m, k, t):
    M = math.comb(t + m + 1, 2)
    num = sum((6 ** d) * math.comb(M, d) for d in range(k + 1))
    return Fraction(num, r ** k)


def g6_subgroup(r):
    lam = next(x for x in range(r) if (x * x + x + 1) % r == 0)
    lam2 = (lam * lam) % r
    g6 = {1, r - 1, lam, (r - lam) % r, lam2, (r - lam2) % r}
    assert len(g6) == 6 and 0 not in g6
    return lam, g6


def terminal_win_count(secrets, m, k):
    if not secrets:
        return 0
    best = 0
    for J in itertools.combinations(range(m), k):
        counts = defaultdict(int)
        for n in secrets:
            counts[tuple(n[j] for j in J)] += 1
        mx = max(counts.values())
        if mx > best:
            best = mx
    return best


def g6_canon_scalar(x, g6, r):
    """Canonical G6 orbit representative of scalar x in ZMod r (0 -> 0)."""
    if x == 0:
        return 0
    return min((u * x) % r for u in g6)


def exact_t0_g6_opt(r, m, k, g6):
    """
    Exact t=0 G6-orbit optimal success probability: adversary observes the G6-orbit
    equality partition of {P (1), Q_1 (n_1), ..., Q_m (n_m)} AND for each collision
    Q_i in G6*Q_j observes the exact ratio u in G6 (since phi is efficiently computable!).
    """
    buckets = defaultdict(list)
    for n in itertools.product(range(r), repeat=m):
        # Canonical handle: pair (orbit_rep, relative_u)
        # Specifically, for each of {1, n_1..n_m}, record its G6-orbit id and ratio to first rep in that orbit
        vals = (1,) + n
        orbit_first = {}
        sig = []
        nxt_id = 0
        for v in vals:
            orb = g6_canon_scalar(v, g6, r)
            if orb not in orbit_first:
                orbit_first[orb] = (nxt_id, v)
                sig.append((nxt_id, 1 if v != 0 else 0))
                nxt_id += 1
            else:
                oid, v0 = orbit_first[orb]
                u = 0 if v == 0 else (v * pow(v0, -1, r)) % r
                sig.append((oid, u))
        buckets[tuple(sig)].append(n)
    wins = sum(terminal_win_count(b, m, k) for b in buckets.values())
    return Fraction(wins, r ** m)


def main():
    separations = []
    t0_cells = []
    all_le_bound = True

    for r in (7, 13, 19):
        lam, g6 = g6_subgroup(r)
        for m in (2, 3):
            all_n = list(itertools.product(range(r), repeat=m))
            e_tg6 = [n for n in all_n if n[0] in g6]
            assert len(e_tg6) == 6 * (r ** (m - 1))

            # Fixed u = lam in G6: E_TT6(u) = {n : n_0 = u * n_1 and n_1 not in G6}
            e_tt6_u = [n for n in all_n if n[0] == (lam * n[1]) % r and n[1] not in g6]
            assert len(e_tt6_u) == (r - 6) * (r ** (m - 2))

            # Conditional win probs on fixed u in E_TG6 (n_0 = 1) vs E_TT6(lam)
            e_tg6_u = [n for n in all_n if n[0] == 1]
            p1_tg = Fraction(terminal_win_count(e_tg6_u, m, 1), len(e_tg6_u))
            p2_tg = Fraction(terminal_win_count(e_tg6_u, m, 2), len(e_tg6_u))
            p1_tt = Fraction(terminal_win_count(e_tt6_u, m, 1), len(e_tt6_u))
            p2_tt = Fraction(terminal_win_count(e_tt6_u, m, 2), len(e_tt6_u))

            assert p1_tg == Fraction(1, 1)
            assert p2_tg == Fraction(1, r)
            assert p1_tt == Fraction(1, r - 6)
            assert p2_tt == Fraction(1, r - 6)
            assert p2_tt > p2_tg
            if r >= 13:
                assert p1_tt < p1_tg

            separations.append({
                "r": r, "m": m, "lam": lam,
                "E_TG6_size": len(e_tg6),
                "E_TT6_fixed_u_size": len(e_tt6_u),
                "cond_p1_TG6": str(p1_tg),
                "cond_p2_TG6": str(p2_tg),
                "cond_p1_TT6": str(p1_tt),
                "cond_p2_TT6": str(p2_tt),
            })

            for k in range(1, m + 1):
                popt = exact_t0_g6_opt(r, m, k, g6)
                bnd = r50_1_bound(r, m, k, 0)
                ok = popt <= bnd
                if not ok:
                    all_le_bound = False
                t0_cells.append({
                    "r": r, "m": m, "k": k, "t": 0,
                    "P_opt_G6": str(popt),
                    "R50_1_bound": str(bnd),
                    "ratio": str(popt / bnd),
                    "le_bound": ok,
                })

    out = {
        "ok": all_le_bound,
        "all_cells_le_r50_1_bound": all_le_bound,
        "separation_count": len(separations),
        "t0_cell_count": len(t0_cells),
        "separations": separations,
        "t0_cells": t0_cells,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
