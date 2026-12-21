#!/usr/bin/env python3
"""Stdlib verifier for T-3298: curve checks, 4320 scalar matches, 480 EC checks, CIs."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
CELLS = ((2, 16), (2, 32), (2, 64), (4, 8), (4, 16), (4, 32), (6, 8), (6, 16), (6, 32))
LS = (1, 4, 16)


def is_prime(n):
    if n < 2:
        return False
    for p in MR:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        s = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        s = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    return (x3, (s * (x1 - x3) - y1) % p)


def ec_mul(k, P, a, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def secret(g, ci, ti, r):
    h = hashlib.sha256(f"MINL_TARGET_{g}_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def cluster_ci(curve_deltas, seed):
    rng = random.Random(seed)
    means = []
    for _ in range(2000):
        vals = []
        for _ in range(20):
            vals.extend(curve_deltas[rng.randrange(20)])
        means.append(sum(vals) / len(vals))
    means.sort()
    all_v = [x for lst in curve_deltas for x in lst]
    return sum(all_v) / len(all_v), [
        round(means[int(0.025 * len(means))], 4),
        round(means[int(0.975 * len(means))], 4),
    ]


def main():
    t0 = time.perf_counter()
    b64 = open("min_l_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    j0 = []
    for _ in range(20):
        p, b, r, px, py, beta, lam = struct.unpack_from("<QQQQQQQ", raw, pos)
        pos += 56
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p
        assert (py * py - (px * px * px + b)) % p == 0
        assert ec_mul(r, (px, py), 0, p) is None
        assert pow(beta, 3, p) == 1 and beta != 1
        assert pow(lam, 3, r) == 1 and lam != 1
        j0.append((p, 0, r, (px, py)))
    j4 = []
    for _ in range(20):
        p, a, r, px, py, ip, lam, cof = struct.unpack_from("<QQQQQQQQ", raw, pos)
        pos += 64
        assert is_prime(p) and is_prime(r) and p % 4 == 1 and r % 4 == 1 and cof in (4, 8)
        assert (p + 1 - cof * r) ** 2 <= 4 * p
        assert (py * py - (px * px * px + a * px)) % p == 0
        assert ec_mul(r, (px, py), a, p) is None
        assert (ip * ip) % p == p - 1
        assert (lam * lam) % r == r - 1
        j4.append((p, a, r, (px, py)))

    data = {}
    seen = set()
    ec_verified = 0
    for _ in range(4320):
        g, ci, ti, jt, L, sol, adds, rk, esc, l2, caps = struct.unpack_from("<BBBBBBQQLLH", raw, pos)
        pos += 32
        assert (g, jt) in CELLS and 0 <= ci < 20 and 0 <= ti < 8 and L in LS and sol == 1
        p, a, r, P = j4[ci] if g == 4 else j0[ci]
        sec = secret(g, ci, ti, r)
        assert rk == sec
        Q = ec_mul(sec, P, a, p)
        if (g, ci, ti) not in seen:
            seen.add((g, ci, ti))
            assert ec_mul(rk, P, a, p) == Q
            ec_verified += 1
        key = (g, jt, L, ci, ti)
        assert key not in data
        data[key] = (adds, esc, l2, caps)
    assert pos == len(raw) and len(data) == 4320 and ec_verified == 480

    l1_esc_ratio = {}
    l4_esc_ratio = {}
    l1_over_l16 = {}
    delta = {}
    l1_caps = 0
    cell_stats = {}
    for g, jt in CELLS:
        curves = j4 if g == 4 else j0
        pe = 1e6 / (float(g) * jt)
        means = {}
        for L in LS:
            ratios = []
            ta = te = tc = 0
            for ci in range(20):
                sr = math.sqrt(curves[ci][2])
                for ti in range(8):
                    ad, es, _, cp = data[(g, jt, L, ci, ti)]
                    ratios.append(ad / sr)
                    ta += ad
                    te += es
                    tc += cp
            means[L] = sum(ratios) / len(ratios)
            epm = 1e6 * te / ta
            cell_stats[f"g{g}_j{jt}_L{L}"] = [round(means[L], 4), round(epm, 1), tc]
            if L == 1:
                l1_esc_ratio[f"g{g}_j{jt}"] = round(epm / pe, 4)
                l1_caps += tc
            elif L == 4:
                l4_esc_ratio[f"g{g}_j{jt}"] = round(epm / pe, 4)
        l1_over_l16[f"g{g}_j{jt}"] = round(means[1] / means[16], 4)
        cd = [[] for _ in range(20)]
        for ci in range(20):
            sr = math.sqrt(curves[ci][2])
            for ti in range(8):
                cd[ci].append((data[(g, jt, 1, ci, ti)][0] - data[(g, jt, 16, ci, ti)][0]) / sr)
        dm, dci = cluster_ci(cd, 8000 + 100 * g + jt)
        delta[f"g{g}_j{jt}"] = [round(dm, 4), dci]

    c_zero = l1_caps == 0
    c_l1_esc = all(0.95 <= v <= 1.12 for v in l1_esc_ratio.values())
    c_l1_l16 = all(0.85 <= v <= 1.15 for v in l1_over_l16.values())
    c_l4_esc = all(0.97 <= v <= 1.05 for v in l4_esc_ratio.values())
    n_hi = sum(1 for v in l1_over_l16.values() if v > 1.30)
    if c_zero and c_l1_esc and c_l1_l16 and c_l4_esc:
        verdict = "supports"
    elif l1_caps > 5 or n_hi >= 2:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    print(json.dumps({
        "ok": True,
        "solves": 4320,
        "ec_verified": ec_verified,
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "criteria": {
            "l1_zero_caps": c_zero,
            "l1_esc_95_112": c_l1_esc,
            "l1_over_l16_85_115": c_l1_l16,
            "l4_esc_97_105": c_l4_esc,
        },
        "l1_caps_total": l1_caps,
        "l1_esc_ratio": l1_esc_ratio,
        "l4_esc_ratio": l4_esc_ratio,
        "l1_over_l16": l1_over_l16,
        "delta_l1_minus_l16": delta,
        "verify_s": round(time.perf_counter() - t0, 4),
    }))


if __name__ == "__main__":
    main()
