#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for generic G_2 negation-map Pollard-rho at J=64 (2,880 solves)."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
DBS = (9, 12, 14)
EMS = (0, 3, 6)


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        s = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        s = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    return (x3, (s * (x1 - x3) - y1) % p)


def ec_mul(k, P, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def derive_secret(ci, ti, r):
    h = hashlib.sha256(f"G2J64_TARGET_{ci}_{ti}".encode("ascii")).digest()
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
    return sum(all_v) / len(all_v), [round(means[int(0.025 * len(means))], 4), round(means[int(0.975 * len(means))], 4)]


def main():
    t0 = time.perf_counter()
    b64 = open("g2_j64_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    curves = []
    for _ in range(20):
        p, b, r, px, py, beta, lam = struct.unpack_from("<QQQQQQQ", raw, pos)
        pos += 56
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p
        assert (py * py - (px * px * px + b)) % p == 0
        P = (px, py)
        assert ec_mul(r, P, p) is None
        curves.append((p, b, r, P))

    data = {}
    seen = set()
    ec_verified = 0
    for _ in range(2880):
        ci, ti, db, em, sol, adds, rk, esc, l2, caps = struct.unpack_from("<BBBBBQQLLH", raw, pos)
        pos += 31
        assert 0 <= ci < 20 and 0 <= ti < 16 and db in DBS and em in EMS and sol == 1
        p, b, r, P = curves[ci]
        sec = derive_secret(ci, ti, r)
        assert rk == sec
        if (ci, ti) not in seen:
            seen.add((ci, ti))
            assert ec_mul(rk, P, p) == ec_mul(sec, P, p)
            ec_verified += 1
        key = (ci, ti, db, em)
        assert key not in data
        data[key] = (adds, esc, l2, caps)
    assert pos == len(raw) and len(data) == 2880 and ec_verified == 320

    cells = {}
    esc_drop = {}
    d_6_0 = {}
    d_6_3 = {}
    for db in DBS:
        for em in EMS:
            ar = []
            ta = te = tl = tc = 0
            for ci in range(20):
                sr = math.sqrt(curves[ci][2])
                for ti in range(16):
                    ad, es, l2, cp = data[(ci, ti, db, em)]
                    ar.append(ad / sr)
                    ta += ad; te += es; tl += l2; tc += cp
            cells[f"d{db}_e{em}"] = {
                "mean_asr": round(sum(ar) / len(ar), 4),
                "esc_per_m": round(1e6 * te / ta, 1),
                "lag2_frac": round(tl / max(1, te), 4),
                "caps": tc,
            }
        e0 = cells[f"d{db}_e0"]["esc_per_m"]
        e6 = cells[f"d{db}_e6"]["esc_per_m"]
        esc_drop[str(db)] = round((e0 - e6) / e0, 4)
        cd0 = [[] for _ in range(20)]
        cd3 = [[] for _ in range(20)]
        for ci in range(20):
            sr = math.sqrt(curves[ci][2])
            for ti in range(16):
                a0 = data[(ci, ti, db, 0)][0]
                a3 = data[(ci, ti, db, 3)][0]
                a6 = data[(ci, ti, db, 6)][0]
                cd0[ci].append((a6 - a0) / sr)
                cd3[ci].append((a6 - a3) / sr)
        m0, ci0 = cluster_ci(cd0, 6000 + db)
        m3, ci3 = cluster_ci(cd3, 7000 + db)
        d_6_0[str(db)] = [round(m0, 4), ci0]
        d_6_3[str(db)] = [round(m3, 4), ci3]

    c0 = cells["d9_e0"]["caps"]
    c6 = cells["d9_e6"]["caps"]
    cap_drop = (c0 - c6) / max(1, c0)
    c_esc = all(esc_drop[str(d)] >= 0.50 for d in DBS)
    c_caps = cap_drop >= 0.90
    c_delta = d_6_0["9"][0] <= -0.05 and d_6_0["9"][1][1] < 0.0
    if c_esc and c_caps and c_delta:
        verdict = "supports"
    elif esc_drop["9"] < 0.20 or (d_6_0["9"][1][0] <= 0.0 <= d_6_0["9"][1][1]):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    print(json.dumps({
        "ok": True,
        "solves": 2880,
        "ec_verified": ec_verified,
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "criteria": {"esc_drop_50": c_esc, "cap_drop_90": c_caps, "d9_delta_lt_neg005": c_delta},
        "esc_drop_vs_em0": esc_drop,
        "d9_cap_drop_frac": round(cap_drop, 4),
        "delta_em6_minus_em0": d_6_0,
        "delta_em6_minus_em3": d_6_3,
        "cells": cells,
        "verify_s": round(time.perf_counter() - t0, 4),
    }))


if __name__ == "__main__":
    main()
