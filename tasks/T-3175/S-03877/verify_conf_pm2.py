#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for the 44-bit j=0 G_6 DP Pollard-rho confluence experiment."""
import base64
import hashlib
import json
import math
import random
import statistics
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (64, 256, 1024)
DBS = (9, 14, 16)
EMS = (0, 2, 3, 6)
SQRT_PI_12 = math.sqrt(math.pi / 12.0)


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
    h = hashlib.sha256(f"CONFPM2_TARGET_{ci}_{ti}".encode("ascii")).digest()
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
    b64 = open("conf_pm2_pack.b64", "r").read().strip()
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

    data = {}
    seen_targets = set()
    ec_verified = 0
    for _ in range(5760):
        ci, ti, ji, db, em, solved, adds, reck, esc, lag2, caps = struct.unpack_from("<BBBBBBQQLLH", raw, pos)
        pos += 32
        assert 0 <= ci < 20 and 0 <= ti < 8 and 0 <= ji < 3 and db in DBS and em in EMS and solved == 1
        jtab = JS[ji]
        p, b, r, P = curves[ci]
        sec = derive_secret(ci, ti, r)
        assert reck == sec
        if (ci, ti) not in seen_targets:
            seen_targets.add((ci, ti))
            assert ec_mul(reck, P, p) == ec_mul(sec, P, p)
            ec_verified += 1
        key = (ci, ti, jtab, db, em)
        assert key not in data
        data[key] = (adds, esc, lag2, caps)
    assert pos == len(raw) and len(data) == 5760 and ec_verified == 160

    cells = {}
    em2_law = {}
    em6_vs_em2 = {}
    em2_esc_ratio = {}
    for jtab in JS:
        em2_e_tot = 0
        em2_a_tot = 0
        for db in DBS:
            pred_nc = SQRT_PI_12 * math.sqrt(1.0 + (2 ** db) / (6.0 * jtab))
            for em in EMS:
                ar = []
                tot_a = tot_e = tot_l2 = tot_c = 0
                for ci in range(20):
                    sr = math.sqrt(curves[ci][2])
                    for ti in range(8):
                        a, e, l2, c = data[(ci, ti, jtab, db, em)]
                        ar.append(a / sr)
                        tot_a += a
                        tot_e += e
                        tot_l2 += l2
                        tot_c += c
                m_asr = sum(ar) / len(ar)
                epm = 1e6 * tot_e / tot_a
                l2f = tot_l2 / max(1, tot_e)
                cells[f"j{jtab}_d{db}_e{em}"] = [round(m_asr, 4), round(epm, 1), round(l2f, 4), tot_c]
                if em == 2:
                    em2_law[f"j{jtab}_d{db}"] = round(m_asr / pred_nc, 4)
                    em2_e_tot += tot_e
                    em2_a_tot += tot_a
            # paired em6 - em2 (20-curve cluster CI)
            cd = [[] for _ in range(20)]
            for ci in range(20):
                sr = math.sqrt(curves[ci][2])
                for ti in range(8):
                    a2 = data[(ci, ti, jtab, db, 2)][0]
                    a6 = data[(ci, ti, jtab, db, 6)][0]
                    cd[ci].append((a6 - a2) / sr)
            dm, dci = cluster_ci(cd, 4000 + jtab + db)
            em6_vs_em2[f"j{jtab}_d{db}"] = [round(dm, 4), dci]
        pred_epm = 1e6 / (6.0 * jtab)
        em2_esc_ratio[str(jtab)] = round((1e6 * em2_e_tot / em2_a_tot) / pred_epm, 4)

    c_esc = all(0.97 <= v <= 1.03 for v in em2_esc_ratio.values())
    c_law = all(0.80 <= v <= 1.35 for v in em2_law.values())
    c_em6_beats = all(em6_vs_em2[f"j{j}_d{d}"][1][1] < 0.0 for j in JS for d in (14, 16))
    c_em6_flat = all(cells[f"j{j}_d{d}_e6"][0] <= 1.25 for j in JS for d in DBS)
    c_j64_clean = all(
        cells[f"j64_d{d}_e6"][2] >= 0.98 and cells[f"j64_d{d}_e6"][1] < cells[f"j64_d{d}_e0"][1]
        for d in DBS
    )
    if c_esc and c_law and c_em6_beats and c_em6_flat and c_j64_clean:
        verdict = "supports"
    elif (not c_law) and (not c_em6_beats):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "solves": 5760,
        "ec_verified": ec_verified,
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "criteria": {"esc_1_6J": c_esc, "nc_law": c_law, "em6_beats_em2": c_em6_beats, "em6_flat": c_em6_flat, "j64_clean": c_j64_clean},
        "em2_esc_ratio": em2_esc_ratio,
        "em2_law_ratio": em2_law,
        "em6_minus_em2": em6_vs_em2,
        "cells": cells,
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
