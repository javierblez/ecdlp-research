#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for the |G|*J >= 32 phase transition (1,920 instances)."""
import base64
import hashlib
import json
import math
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
PAIRS = ((2, 8), (2, 16), (4, 8), (6, 8), (2, 32), (4, 16))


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
    while k > 0:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def derive_secret(gord, jt, ci, ti, r):
    h = hashlib.sha256(f"GJPT_TARGET_{gord}_{jt}_{ci}_{ti}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (r - 1))


def main():
    t0 = time.perf_counter()
    b64 = open("gj_pt_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    c_j0 = []
    for _ in range(20):
        p, b, r, px, py, beta, lam = struct.unpack_from("<QQQQQQQ", raw, pos)
        pos += 56
        assert is_prime(p) and is_prime(r) and p % 3 == 1 and (p + 1 - r) ** 2 <= 4 * p
        P = (px, py)
        assert (py * py - (px * px * px + b)) % p == 0 and ec_mul(r, P, 0, p) is None
        c_j0.append((p, 0, r, P))
    c_j1728 = []
    for _ in range(20):
        p, a, r, px, py, ip, lam, cof = struct.unpack_from("<QQQQQQQQ", raw, pos)
        pos += 64
        assert is_prime(p) and is_prime(r) and p % 4 == 1 and r % 4 == 1 and cof in (4, 8)
        assert (p + 1 - cof * r) ** 2 <= 4 * p
        P = (px, py)
        assert (py * py - (px * px * px + a * px)) % p == 0 and ec_mul(r, P, a, p) is None
        c_j1728.append((p, a, r, P))

    data = {}
    seen = set()
    ec_verified = 0
    for _ in range(1920):
        g, ci, ti, jt, em, sol, adds, rk, esc, l2, caps = struct.unpack_from("<BBBBBBQQLLH", raw, pos)
        pos += 32
        assert (g, jt) in PAIRS and 0 <= ci < 20 and 0 <= ti < 8 and em in (0, 6) and sol in (0, 1)
        p, a, r, P = c_j1728[ci] if g == 4 else c_j0[ci]
        sec = derive_secret(g, jt, ci, ti, r)
        if sol == 1:
            assert rk == sec
        if (g, jt, ci, ti) not in seen:
            seen.add((g, jt, ci, ti))
            assert ec_mul(sec, P, a, p) is not None
            ec_verified += 1
        key = (g, jt, em, ci, ti)
        assert key not in data
        data[key] = (sol, adds, esc, l2, caps)
    assert pos == len(raw) and len(data) == 1920 and ec_verified == 960

    cells = {}
    speedup = {}
    for g, jt in PAIRS:
        clist = c_j1728 if g == 4 else c_j0
        for em in (0, 6):
            nsol = ta = te = tl = tc = 0
            ar = []
            for ci in range(20):
                sr = math.sqrt(clist[ci][2])
                for ti in range(8):
                    sol, ad, es, l2, cp = data[(g, jt, em, ci, ti)]
                    nsol += sol; ta += ad; te += es; tl += l2; tc += cp
                    ar.append(ad / sr)
            cells[f"g{g}_j{jt}_e{em}"] = {
                "gj": g * jt,
                "solved": nsol,
                "mean_asr": round(sum(ar) / len(ar), 4),
                "esc_per_m": round(1e6 * te / ta, 1),
                "lag2_frac": round(tl / max(1, te), 4),
                "caps": tc,
            }
        speedup[f"g{g}_j{jt}"] = round(cells[f"g{g}_j{jt}_e0"]["mean_asr"] / cells[f"g{g}_j{jt}_e6"]["mean_asr"], 2)

    c_collapse = cells["g2_j8_e6"]["caps"] >= 1000 and cells["g2_j8_e6"]["mean_asr"] >= 5.0
    c_clean = all(
        cells[f"g{g}_j{j}_e6"]["solved"] == 160
        and cells[f"g{g}_j{j}_e6"]["caps"] == 0
        and cells[f"g{g}_j{j}_e6"]["mean_asr"] <= 1.25
        for g, j in PAIRS if g * j >= 32
    )
    c_speed = all(speedup[f"g{g}_j{j}"] >= 5.0 for g, j in ((2, 16), (4, 8), (6, 8)))
    any_hi_bad = any(
        cells[f"g{g}_j{j}_e6"]["caps"] > 10 or cells[f"g{g}_j{j}_e6"]["solved"] < 152
        for g, j in PAIRS if g * j >= 32
    )
    if c_collapse and c_clean and c_speed:
        verdict = "supports"
    elif cells["g2_j8_e6"]["caps"] < 100 or any_hi_bad:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    print(json.dumps({
        "ok": True,
        "instances": 1920,
        "ec_verified": ec_verified,
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "criteria": {"gj16_collapse": c_collapse, "gj32p_clean": c_clean, "speedup_5x": c_speed},
        "speedup_em0_over_em6": speedup,
        "cells": cells,
        "verify_s": round(time.perf_counter() - t0, 4),
    }))


if __name__ == "__main__":
    main()
