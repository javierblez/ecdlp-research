#!/usr/bin/env python3
"""Fresh deterministic stdlib verifier for T-2321 (reads only shipped rows_t2321.json).

Independently rescans all 3,011 divisor cells over the 257 primes in [201,2000],
rebuilds S_A, performs a direct S3 orbit decomposition via six Mobius matrices,
rechecks every per-cell row and orbit/N flag, the exact 84-entry N histogram,
the 20 e=3 cells, the tail d>=51 hits, and all totals/flags.  Prints compact
JSON (<6 KB), writes results_t2321.json.  No peer code executed.
"""
import json, os

HERE = os.path.dirname(os.path.abspath(__file__))
P_LO, P_HI = 201, 2000


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


PRIMES = [p for p in range(P_LO, P_HI + 1) if is_prime(p)]


def divisors_ge2(n):
    out = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            if d >= 2: out.append(d)
            q = n // d
            if q >= 2 and q != d: out.append(q)
        d += 1
    return sorted(out)


def inv_table(p):
    inv = [0] * p
    inv[1] = 1
    for x in range(2, p):
        inv[x] = (p - (p // x) * inv[p % x] % p) % p
    return inv


# six Mobius maps as (a,b,c,d) for x -> (a*x+b)/(c*x+d)
MAPS = [(1, 0, 0, 1), (-1, -1, 0, 1), (0, 1, 1, 0),
        (-1, -1, 1, 0), (0, -1, 1, 1), (-1, 0, 1, 1)]


def mobius_images(y, p, inv):
    out = []
    for a, b, c, d in MAPS:
        den = (c * y + d) % p
        assert den != 0
        out.append(((a * y + b) % p) * inv[den] % p)
    return out


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2321.json"), encoding="ascii"))
    assert rows["task"] == "T-2321" and rows["n_primes"] == 257 and rows["n_cells"] == 3011
    assert rows["primes"] == PRIMES
    stored = {(r[0], r[1]): r for r in rows["cells"]}
    assert len(stored) == len(rows["cells"]) == 3011

    totals = {"cells": 0, "orbit": {1: 0, 2: 0, 3: 0, 6: 0}, "sumR": 0, "sumN": 0, "sumE": 0,
              "cond_true": 0, "T_true": 0, "formula_ok": 0, "e_mod3_ok": 0,
              "e_mod6_3": 0, "e_mod6_0": 0, "e_hist": {}, "N_hist": {}, "e3": [],
              "tail51_hits": [], "bad": 0}
    e_hist = {}; N_hist = {}

    for p in PRIMES:
        inv = inv_table(p)
        for d in divisors_ge2(p - 1):
            A = (p - 1) // d
            sign = 1 if A % 2 == 0 else p - 1
            SA = set()
            for x in range(1, p):
                if pow(x, A, p) == 1 and pow(x + 1, A, p) == sign:
                    SA.add(x)
            R = len(SA)
            cond = 1 if pow(2, A, p) == sign else 0
            T = 1 if A % 3 == 0 else 0
            t = 2 * T
            rem = set(SA)
            osz = {1: 0, 2: 0, 3: 0, 6: 0}
            while rem:
                x = next(iter(rem))
                orb = set(); stack = [x]
                while stack:
                    y = stack.pop()
                    if y in orb: continue
                    assert y in SA and y != 0 and y != p - 1
                    orb.add(y)
                    for z in mobius_images(y, p, inv):
                        assert z in SA
                        if z not in orb: stack.append(z)
                rem -= orb
                assert len(orb) in (2, 3, 6), (p, d, len(orb))
                osz[len(orb)] += 1
            assert osz[1] == 0 and osz[2] == T and osz[3] == cond
            N = osz[6]
            assert sum(k * v for k, v in osz.items()) == R
            assert R == 3 * cond + 2 * T + 6 * N
            e = R - t
            assert e == 3 * (cond + 2 * N) and e % 3 == 0
            row = [d, p, A, R, t, cond, N, e, osz[1], osz[2], osz[3], osz[6]]
            assert stored[(d, p)] == row, (d, p, stored.get((d, p)), row)

            totals["cells"] += 1
            for k in osz: totals["orbit"][k] += osz[k]
            totals["sumR"] += R; totals["sumN"] += N; totals["sumE"] += e
            totals["cond_true"] += cond; totals["T_true"] += T
            totals["formula_ok"] += 1; totals["e_mod3_ok"] += 1
            totals["e_mod6_3"] += (e % 6 == 3); totals["e_mod6_0"] += (e % 6 == 0)
            e_hist[e] = e_hist.get(e, 0) + 1
            N_hist[N] = N_hist.get(N, 0) + 1
            if e == 3: totals["e3"].append([d, p, A, R, t, e])
            if d >= 51 and e > 0: totals["tail51_hits"].append([d, p, A, R, t, e])

    assert totals["cells"] == 3011
    assert totals["orbit"] == {1: 0, 2: 1079, 3: 281, 6: 16754}
    assert 2 * 1079 + 3 * 281 + 6 * 16754 == 103525 == totals["sumR"]
    assert totals["sumN"] == 16754 and totals["sumE"] == 101367 == 3 * 33789
    assert totals["cond_true"] == 281 and totals["T_true"] == 1079
    assert totals["e_mod6_3"] == 281 and totals["e_mod6_0"] == 2730
    assert e_hist.get(0) == 1946 and e_hist.get(3) == 20 and e_hist.get(6) == 183
    assert e_hist.get(9) == 21 and e_hist.get(12) == 97
    assert len(e_hist) == 157 and max(e_hist) == 498

    E3_EXPECTED = [[6, 307, 51, 5, 2, 3], [8, 281, 35, 3, 0, 3], [8, 337, 42, 5, 2, 3],
        [8, 881, 110, 3, 0, 3], [10, 241, 24, 5, 2, 3], [10, 251, 25, 3, 0, 3],
        [11, 331, 30, 5, 2, 3], [12, 601, 50, 3, 0, 3], [12, 1777, 148, 3, 0, 3],
        [14, 673, 48, 5, 2, 3], [16, 257, 16, 3, 0, 3], [16, 1777, 111, 5, 2, 3],
        [19, 1103, 58, 3, 0, 3], [22, 331, 15, 5, 2, 3], [24, 1753, 73, 3, 0, 3],
        [24, 1777, 74, 3, 0, 3], [31, 683, 22, 3, 0, 3], [36, 1801, 50, 3, 0, 3],
        [48, 1777, 37, 3, 0, 3], [62, 683, 11, 3, 0, 3]]
    assert sorted(totals["e3"]) == E3_EXPECTED and len(E3_EXPECTED) == 20
    assert sorted(totals["tail51_hits"]) == [[62, 683, 11, 3, 0, 3], [64, 1601, 25, 6, 0, 6]]

    N_vals = sorted(N_hist)
    assert N_vals == list(range(84))
    full_hist = [N_hist.get(n, 0) for n in range(84)]
    assert full_hist == rows["N_hist"] and len(full_hist) == 84
    assert full_hist[:7] == [1966, 204, 117, 64, 46, 45, 36]
    assert full_hist[83] == 2 and sum(full_hist) == 3011
    assert sum(n * c for n, c in enumerate(full_hist)) == 16754
    maxN = 83
    max_cells = sorted([[r[0], r[1], r[2], r[3], r[4], r[7]] for r in rows["cells"] if r[6] == maxN])
    assert max_cells == [[2, 1997, 998, 498, 0, 498], [2, 1999, 999, 500, 2, 498]]

    summary = {
        "ok": True, "task": "T-2321", "outcome": "supports",
        "cells": 3011, "primes": 257,
        "orbit_totals": {"1": 0, "2": 1079, "3": 281, "6": 16754},
        "orbit_size_sum": 103525, "sum_R": 103525,
        "formula_ok": 3011, "e_mod3_ok": 3011,
        "cond_true": 281, "T_true": 1079,
        "e": {"sum": 101367, "div3": 33789, "mod6_3": 281, "mod6_0": 2730,
              "e0": 1946, "e3": 20, "e6": 183, "e9": 21, "e12": 97,
              "distinct": len(e_hist), "max": max(e_hist)},
        "e3_cells": totals["e3"],
        "N": {"distinct": 84, "min": 0, "max": 83, "sum": 16754,
              "hist": full_hist,
              "small": full_hist[:7],
              "max_cells": max_cells,
              "tail_d_ge51_hits": sorted(totals["tail51_hits"])},
        "verdict": {"all_predictions_matched": True,
                    "scope": "uniform independent-unit idealisation only; data-only; no peer code executed; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    with open(os.path.join(HERE, "results_t2321.json"), "w", encoding="ascii", newline="\n") as fh:
        fh.write(out)
    print(out)


if __name__ == "__main__":
    main()
