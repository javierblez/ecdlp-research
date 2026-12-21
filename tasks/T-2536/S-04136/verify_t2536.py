#!/usr/bin/env python3
"""Stdlib verifier for the T-2536 Sidon versus matched-random spectral-gap grid."""
import base64
import hashlib
import json
import math
import os
import statistics
import time
import zlib

Z = 1.959963984540054
MASK = (1 << 64) - 1


def splitmix64(state):
    state = (state + 0x9E3779B97F4A7C15) & MASK
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return state, z ^ (z >> 31)


def random_set(r, m, t):
    st = 0xA11CE ^ ((r << 20) & MASK) ^ ((m << 8) & MASK) ^ t
    seen = {0}
    out = [0]
    while len(out) < m:
        st, z = splitmix64(st)
        x = 1 + (z % (r - 1))
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, t = n - 1, 0
    while d % 2 == 0:
        d //= 2
        t += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(t - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def is_sidon(S, r):
    seen = set()
    for i, a in enumerate(S):
        for j, b in enumerate(S):
            if i == j:
                continue
            d = (a - b) % r
            if d in seen:
                return False
            seen.add(d)
    return True


def symmetrize(S, r):
    out = []
    seen = set()
    for a in S:
        for b in (a % r, (-a) % r):
            if b not in seen:
                seen.add(b)
                out.append(b)
    return out


def lambda2_dir(S, r, cos_t, sin_t):
    m = len(S)
    best = 0.0
    for k in range(1, r):
        re = 0.0
        im = 0.0
        for a in S:
            idx = (k * a) % r
            re += cos_t[idx]
            im += sin_t[idx]
        mag = math.hypot(re, im) / m
        if mag > best:
            best = mag
    return best


def lambda2_sym(S, r, cos_t):
    n = len(S)
    best = 0.0
    for k in range(1, r):
        re = 0.0
        for a in S:
            re += cos_t[(k * a) % r]
        mag = abs(re) / n
        if mag > best:
            best = mag
    return best


def wilson_lo(k, n):
    p = k / n
    den = 1.0 + Z * Z / n
    ctr = (p + Z * Z / (2.0 * n)) / den
    hw = (Z / den) * math.sqrt(p * (1.0 - p) / n + Z * Z / (4.0 * n * n))
    return ctr - hw


def verdict(med, w10, w1, n):
    if w10 / n >= 0.75 and wilson_lo(w10, n) > 0.60:
        return "supports"
    if med <= 1.03 or w1 / n < 0.55:
        return "refutes"
    return "inconclusive"


def arm_stats(cells, sid_key, rnd_key):
    ratios = []
    for c in cells:
        if not c["feasible"]:
            continue
        sg = [1.0 - x for x in c[sid_key]]
        rg = [1.0 - x for x in c[rnd_key]]
        ratios.append(statistics.median(sg) / statistics.median(rg))
    n = len(ratios)
    w10 = sum(1 for x in ratios if x >= 1.10)
    w1 = sum(1 for x in ratios if x > 1.0)
    med = statistics.median(ratios)
    return {
        "n": n,
        "median_ratio": round(med, 6),
        "cells_ge_1_10": w10,
        "cells_gt_1": w1,
        "frac_ge_1_10": round(w10 / n, 6),
        "wilson_lo": round(wilson_lo(w10, n), 6),
        "rule": verdict(med, w10, w1, n),
    }


def main():
    t0 = time.monotonic()
    here = os.path.dirname(os.path.abspath(__file__))
    blob = open(os.path.join(here, "t2536_pack.b64")).read().strip()
    raw = zlib.decompress(base64.b64decode(blob))
    sha = hashlib.sha256(raw).hexdigest()[:16]
    data = json.loads(raw)
    primes = data["primes"]
    cells = data["cells"]
    assert len(primes) == 24 and len(cells) == 72
    assert all(is_prime(r) for r in primes)
    for b in (10, 12, 14):
        assert sum(1 for r in primes if r.bit_length() == b) == 8
    n_sidon = 0
    spot = 0
    tables = {}
    for c in cells:
        r, m = c["r"], c["m"]
        pigeon = m * (m - 1) > r - 1
        if not c["feasible"]:
            assert c["sidon"] == []
            if pigeon:
                assert r < 993 and m == 32
            continue
        assert not pigeon
        assert len(c["sidon"]) == 8
        assert len(c["sd"]) == 8 and len(c["rd"]) == 100 and len(c["rs"]) == 100
        rand = [random_set(r, m, t) for t in range(100)]
        if r not in tables:
            tables[r] = (
                [math.cos(2.0 * math.pi * t / r) for t in range(r)],
                [math.sin(2.0 * math.pi * t / r) for t in range(r)],
            )
        cos_t, sin_t = tables[r]
        for S, ref_d, ref_s in zip(c["sidon"], c["sd"], c["ss"]):
            assert len(S) == m and len(set(S)) == m and 0 in S
            assert all(0 <= a < r for a in S)
            assert is_sidon(S, r)
            n_sidon += 1
            got_d = lambda2_dir(S, r, cos_t, sin_t)
            SY = symmetrize(S, r)
            got_s = lambda2_sym(SY, r, cos_t)
            assert abs(got_d - ref_d) < 2e-7 and abs(got_s - ref_s) < 2e-7
            spot += 1
        for S in rand:
            assert len(S) == m and len(set(S)) == m and 0 in S
            assert all(0 <= a < r for a in S)
        for idx in range(4):
            S = rand[idx]
            got_d = lambda2_dir(S, r, cos_t, sin_t)
            SY = symmetrize(S, r)
            got_s = lambda2_sym(SY, r, cos_t)
            assert abs(got_d - c["rd"][idx]) < 2e-7 and abs(got_s - c["rs"][idx]) < 2e-7
            spot += 1
    directed = arm_stats(cells, "sd", "rd")
    symmetric = arm_stats(cells, "ss", "rs")
    rules = {directed["rule"], symmetric["rule"]}
    out = {
        "task": "T-2536",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha,
        "cells_total": 72,
        "cells_feasible": directed["n"],
        "sidon_certified": n_sidon,
        "spectra_recomputed": spot,
        "directed": directed,
        "symmetric": symmetric,
        "verdict": rules.pop() if len(rules) == 1 else "inconclusive",
        "verify_s": round(time.monotonic() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
