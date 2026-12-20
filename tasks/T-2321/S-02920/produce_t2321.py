#!/usr/bin/env python3
"""Fresh deterministic stdlib producer for T-2321.

Scans all 3,011 divisor cells (p prime in [201,2000], divisors d of p-1 with
2 <= d <= p-1, A=(p-1)/d), builds S_A = {x in F_p^* : x^A=1, (x+1)^A=(-1)^A},
performs a direct S3 orbit decomposition via the six Mobius maps, and ships
rows_t2321.json with per-cell orbit/N flags and the full 84-entry N histogram.
No peer code executed.
"""
import collections, json, os, time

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


def six_images(y, p, inv):
    """Six Mobius maps of the S3 subgroup permuting {0,-1,inf}."""
    iy = inv[y]
    iy1 = inv[(y + 1) % p]
    return (
        y,                       # id
        (-1 - y) % p,            # sigma(x) = -1 - x
        iy,                      # tau(x) = 1/x
        (-(y + 1) * iy) % p,     # sigma o tau
        (-iy1) % p,              # tau o sigma
        ((-y) * iy1) % p,        # rho(x) = -x/(x+1)
    )


def orbit_decompose(SA, p, inv):
    rem = set(SA)
    osz = collections.Counter()
    while rem:
        x = next(iter(rem))
        orb = set()
        stack = [x]
        while stack:
            y = stack.pop()
            if y in orb: continue
            assert y in SA and y != 0 and y != p - 1
            orb.add(y)
            for z in six_images(y, p, inv):
                assert z in SA
                if z not in orb: stack.append(z)
        rem -= orb
        osz[len(orb)] += 1
    return osz


def build_cells():
    cells = []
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
            osz = orbit_decompose(SA, p, inv)
            o1 = osz[1]; o2 = osz[2]; o3 = osz[3]; o6 = osz[6]
            assert o1 == 0
            assert sum((k * osz[k]) for k in osz) == R
            assert o2 == T and o3 == cond
            N = o6
            assert R == 3 * cond + 2 * T + 6 * N
            e = R - t
            assert e == 3 * (cond + 2 * N) and e % 3 == 0
            cells.append([d, p, A, R, t, cond, N, e, o1, o2, o3, o6])
    return cells


def main():
    t0 = time.time()
    cells = build_cells()
    assert len(PRIMES) == 257
    assert len(cells) == 3011
    Nhist = [0] * (max(c[6] for c in cells) + 1)
    for c in cells:
        Nhist[c[6]] += 1
    assert len(Nhist) == 84 and Nhist[0] == 1966 and Nhist[83] == 2
    orbit_totals = [sum(c[8] for c in cells), sum(c[9] for c in cells),
                    sum(c[10] for c in cells), sum(c[11] for c in cells)]
    assert orbit_totals == [0, 1079, 281, 16754]
    assert sum(c[3] for c in cells) == 103525
    assert sum(c[7] for c in cells) == 101367
    rows = {
        "task": "T-2321",
        "n_cells": len(cells),
        "n_primes": len(PRIMES),
        "primes": PRIMES,
        "cell_fields": ["d", "p", "A", "R", "t", "cond", "N", "e", "o1", "o2", "o3", "o6"],
        "cells": cells,
        "N_hist": Nhist,
    }
    out = os.path.join(HERE, "rows_t2321.json")
    with open(out, "w", encoding="ascii", newline="\n") as fh:
        json.dump(rows, fh, separators=(",", ":"))
    print("wrote", out, os.path.getsize(out), "bytes; cells", len(cells),
          "orbit_totals", orbit_totals, "sumR", sum(c[3] for c in cells),
          "sumN", sum(c[6] for c in cells), "sumE", sum(c[7] for c in cells),
          "elapsed", round(time.time() - t0, 2), "s")


if __name__ == "__main__":
    main()
