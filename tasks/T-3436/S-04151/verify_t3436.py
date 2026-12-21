#!/usr/bin/env python3
"""Stdlib verifier for T-3436 Cayley first-repeat walks."""
import base64
import json
import math
import os
import random
import time
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
MASK = (1 << 64) - 1
MASTER = 34362026
PRIMES = (4194301, 16777213)
MS = (4, 32, 64)
THRESHOLD = 1.15 * math.sqrt(math.pi / 2.0)


def mix(z):
    z &= MASK
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)


def splitmix_hash(z):
    return mix((z + 0x9E3779B97F4A7C15) & MASK)


def rng_next(state):
    state = (state + 0x9E3779B97F4A7C15) & MASK
    return state, mix(state)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def draw_table(r, m, seed):
    st = seed & MASK
    seen = set()
    out = []
    while len(out) < m:
        st, z = rng_next(st)
        x = 1 + (z % (r - 1))
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def walk_params(r, m, table, inst):
    wseed = (MASTER ^ 0xA5A5A5A5A5A5A5A5 ^ ((r << 20) & MASK) ^ (m << 12) ^ (table << 6) ^ inst) & MASK
    st, z = rng_next(wseed)
    start = 1 + (z % (r - 1))
    st, key = rng_next(st)
    return start, key


def advance(state, key, S, m, r):
    idx = splitmix_hash(key ^ state) % m
    nxt = state + S[idx]
    if nxt >= r:
        nxt -= r
    return nxt


def brent(start, key, S, m, r):
    tortoise = start
    hare = advance(start, key, S, m, r)
    power, lam = 1, 1
    while tortoise != hare:
        if power == lam:
            tortoise = hare
            power *= 2
            lam = 0
        hare = advance(hare, key, S, m, r)
        lam += 1
    tortoise = start
    hare = start
    for _ in range(lam):
        hare = advance(hare, key, S, m, r)
    mu = 0
    while tortoise != hare:
        tortoise = advance(tortoise, key, S, m, r)
        hare = advance(hare, key, S, m, r)
        mu += 1
    return mu, lam


def oracle_T(start, key, S, m, r):
    seen = set()
    x = start
    t = 0
    while x not in seen:
        seen.add(x)
        x = advance(x, key, S, m, r)
        t += 1
    return t


def mean(xs):
    return sum(xs) / len(xs)


def cell_means(walks, r):
    s = math.sqrt(r)
    T = mean([(mu + lam) / s for mu, lam in walks])
    mu = mean([mu / s for mu, lam in walks])
    lam = mean([lam / s for _, lam in walks])
    return T, mu, lam


def percentile(vals, q):
    vals = sorted(vals)
    idx = q * (len(vals) - 1)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return vals[lo]
    w = idx - lo
    return vals[lo] * (1.0 - w) + vals[hi] * w


def pooled(tables):
    stats = {}
    for m in (4, 64):
        Ts, mus, lams = [], [], []
        for r in PRIMES:
            walks = []
            for table in range(30):
                walks.extend(tables[(r, m, table)])
            T, mu, lam = cell_means(walks, r)
            Ts.append(T)
            mus.append(mu)
            lams.append(lam)
        stats[m] = (mean(Ts), mean(mus), mean(lams))
    T4 = stats[4][0]
    D = (stats[4][2] - stats[64][2]) - (stats[4][1] - stats[64][1])
    return T4, D, stats


def main():
    t0 = time.monotonic()
    assert all(is_prime(r) for r in PRIMES)
    blob = open(os.path.join(HERE, "rows.b64")).read().strip()
    rows = zlib.decompress(base64.b64decode(blob)).decode().splitlines()
    assert rows[0].startswith("r ")
    assert len(rows) == 9001
    tables = {}
    spot = 0
    for line in rows[1:]:
        r, m, table, inst, start, mu, lam, oracle = map(int, line.split())
        assert r in PRIMES and m in MS and 0 <= table < 30 and 0 <= inst < 50
        assert mu >= 0 and lam >= 1
        key3 = (r, m, table)
        tables.setdefault(key3, [])
        assert len(tables[key3]) == inst
        tables[key3].append((mu, lam))
        exp_start, key = walk_params(r, m, table, inst)
        assert start == exp_start
        if inst == 0:
            assert oracle == mu + lam
            S = draw_table(r, m, MASTER ^ ((r << 16) & MASK) ^ (m << 8) ^ table)
            got_mu, got_lam = brent(start, key, S, m, r)
            assert (got_mu, got_lam) == (mu, lam)
            assert oracle_T(start, key, S, m, r) == mu + lam
            spot += 1
        else:
            assert oracle == 0
    assert len(tables) == 2 * 3 * 30
    assert all(len(v) == 50 for v in tables.values())

    T4, D, stats = pooled(tables)
    rng = random.Random(3436)
    boot_T, boot_D = [], []
    for _ in range(2000):
        samp = {}
        for r in PRIMES:
            for m in (4, 64):
                chosen = [rng.randrange(30) for _ in range(30)]
                for new_t, old_t in enumerate(chosen):
                    samp[(r, m, new_t)] = tables[(r, m, old_t)]
        # pooled() expects keys (r,m,table); rebuild a compatible view
        t4, d, _ = pooled(samp)
        boot_T.append(t4)
        boot_D.append(d)
    loT, hiT = percentile(boot_T, 0.025), percentile(boot_T, 0.975)
    loD, hiD = percentile(boot_D, 0.025), percentile(boot_D, 0.975)
    if loT > THRESHOLD and loD > 0:
        verdict = "supports"
    elif hiT <= THRESHOLD or hiD <= 0:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    cells = {}
    for r in PRIMES:
        for m in MS:
            walks = []
            for table in range(30):
                walks.extend(tables[(r, m, table)])
            T, mu, lam = cell_means(walks, r)
            cells["%d_%d" % (r, m)] = [round(T, 6), round(mu, 6), round(lam, 6)]

    out = {
        "task": "T-3436",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "walks": 9000,
        "spot_checked": spot,
        "pooled_T4": round(T4, 6),
        "pooled_D": round(D, 6),
        "T4_ci": [round(loT, 6), round(hiT, 6)],
        "D_ci": [round(loD, 6), round(hiD, 6)],
        "threshold": round(THRESHOLD, 6),
        "cells": cells,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
