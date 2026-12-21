#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for T-3105 (44-bit G_6 DP Pollard-rho counter-hashed escape)."""
import base64
import collections
import hashlib
import json
import math
import random
import statistics
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
DBS = (9, 14, 16)
EMS = (0, 2, 1)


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
    y3 = (s * (x1 - x3) - y1) % p
    return (x3, y3)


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
    h = hashlib.sha256(f"T3105_TARGET_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def cluster_ci(curve_deltas, seed):
    # curve_deltas: list of 20 lists of per-instance deltas
    rng = random.Random(seed)
    means = []
    for _ in range(2000):
        vals = []
        for _ in range(20):
            vals.extend(curve_deltas[rng.randrange(20)])
        means.append(sum(vals) / len(vals))
    means.sort()
    all_v = [x for lst in curve_deltas for x in lst]
    return sum(all_v) / len(all_v), [round(means[int(0.025 * len(means))], 5), round(means[int(0.975 * len(means))], 5)]


def main():
    t0 = time.perf_counter()
    b64 = open("t3105_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    curves = []
    for ci in range(20):
        p, b, r, px, py, beta, lam = struct.unpack_from("<QQQQQQQ", raw, pos)
        pos += 56
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p
        assert (py * py - (px * px * px + b)) % p == 0
        assert beta != 1 and pow(beta, 3, p) == 1
        assert lam != 1 and pow(lam, 3, r) == 1
        P = (px, py)
        assert ec_mul(r, P, p) is None
        assert ec_mul(lam, P, p) == ((beta * px) % p, py)
        curves.append((p, b, r, P))

    # Map (ci, ti, db, em) -> (solved, adds, k_rec, esc, caps)
    data = {}
    ec_verified = 0
    seen_targets = set()
    for _ in range(2880):
        ci, ti, db, em, solved, adds, k_rec, esc, caps = struct.unpack_from("<BBBBBQQLH", raw, pos)
        pos += 27
        assert 0 <= ci < 20 and 0 <= ti < 16 and db in DBS and em in EMS
        p, b, r, P = curves[ci]
        assert solved == 1
        sec = derive_secret(ci, ti, r)
        assert k_rec == sec
        if (ci, ti) not in seen_targets:
            seen_targets.add((ci, ti))
            Q = ec_mul(sec, P, p)
            assert ec_mul(k_rec, P, p) == Q
            ec_verified += 1
        key = (ci, ti, db, em)
        assert key not in data
        data[key] = (adds, esc, caps)
    assert pos == len(raw) and len(data) == 2880 and ec_verified == 320

    cells = {}
    deltas_add = {}
    esc_drop = {}
    for db in DBS:
        cd_add = [[] for _ in range(20)]
        cd_esc = [[] for _ in range(20)]
        tot_esc = {0: 0, 2: 0, 1: 0}
        tot_adds = {0: 0, 2: 0, 1: 0}
        for em in EMS:
            ar_list = []
            er_list = []
            caps_tot = 0
            for ci in range(20):
                sr = math.sqrt(curves[ci][2])
                for ti in range(16):
                    a, e, c = data[(ci, ti, db, em)]
                    ar_list.append(a / sr)
                    er_list.append(e / max(1.0, a / 1e6))
                    caps_tot += c
                    tot_esc[em] += e
                    tot_adds[em] += a
            cells[f"db{db}_em{em}"] = {
                "mean_asr": round(sum(ar_list) / len(ar_list), 5),
                "med_asr": round(statistics.median(ar_list), 5),
                "esc_per_m": round(1e6 * tot_esc[em] / tot_adds[em], 2),
                "caps": caps_tot,
            }
        for ci in range(20):
            sr = math.sqrt(curves[ci][2])
            for ti in range(16):
                a0, e0, _ = data[(ci, ti, db, 0)]
                a2, e2, _ = data[(ci, ti, db, 2)]
                cd_add[ci].append((a2 - a0) / sr)
                cd_esc[ci].append((e2 - e0) / max(1.0, a0 / 1e6))
        d_mean, d_ci = cluster_ci(cd_add, 3105 + db)
        deltas_add[str(db)] = {"delta_asr": round(d_mean, 5), "ci95": d_ci}
        r0 = 1e6 * tot_esc[0] / tot_adds[0]
        r2 = 1e6 * tot_esc[2] / tot_adds[2]
        esc_drop[str(db)] = round((r0 - r2) / r0, 4)

    supports = all(
        deltas_add[str(db)]["delta_asr"] <= -0.02
        and deltas_add[str(db)]["ci95"][1] < 0.0
        and esc_drop[str(db)] >= 0.20
        for db in (14, 16)
    )
    refutes = all(
        deltas_add[str(db)]["ci95"][0] <= 0.0 <= deltas_add[str(db)]["ci95"][1]
        or deltas_add[str(db)]["delta_asr"] > 0.0
        for db in DBS
    )
    verdict = "supports" if supports else ("refutes" if refutes else "inconclusive")

    out = {
        "ok": True,
        "task": "T-3105",
        "solves": 2880,
        "targets_ec_verified": ec_verified,
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "cells": cells,
        "paired_delta_em2_minus_em0": deltas_add,
        "esc_density_drop_frac": esc_drop,
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
