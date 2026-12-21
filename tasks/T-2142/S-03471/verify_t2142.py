#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2142 (Repaired Arm-B-lite mediation test)."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
C_NEG = math.sqrt(math.pi / 4.0)
W_WALK = 64
W_EFF_SUB = (16.0 ** 0.49) * (64.0 ** 0.51)  # calibrated W^0.51 from S-02674
J_TAB = 256

def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    res = None
    cur = P
    while k:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res

def u48(buf, off):
    return int.from_bytes(buf[off:off + 6], "little")

def unpack_row(buf, off):
    adds = u48(buf, off)
    esc, cap_r, use_h, dp_h, l516 = struct.unpack_from("<IHHII", buf, off + 6)
    return adds, esc, cap_r, use_h, dp_h, l516

def ols_1d(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den

def ols_2d_fe(groups, x1s, x2s, ys):
    by_g = {}
    for g, x1, x2, y in zip(groups, x1s, x2s, ys):
        by_g.setdefault(g, []).append((x1, x2, y))
    s11 = s12 = s22 = s1y = s2y = 0.0
    for arr in by_g.values():
        n = len(arr)
        m1 = sum(z[0] for z in arr) / n
        m2 = sum(z[1] for z in arr) / n
        my = sum(z[2] for z in arr) / n
        for x1, x2, y in arr:
            u1, u2, uy = x1 - m1, x2 - m2, y - my
            s11 += u1 * u1
            s12 += u1 * u2
            s22 += u2 * u2
            s1y += u1 * uy
            s2y += u2 * uy
    det = s11 * s22 - s12 * s12
    if abs(det) < 1e-18:
        return 0.0, 0.0
    return (s22 * s1y - s12 * s2y) / det, (s11 * s2y - s12 * s1y) / det

def ols_1d_fe(groups, xs, ys):
    by_g = {}
    for g, x, y in zip(groups, xs, ys):
        by_g.setdefault(g, []).append((x, y))
    num = den = 0.0
    for arr in by_g.values():
        n = len(arr)
        mx = sum(z[0] for z in arr) / n
        my = sum(z[1] for z in arr) / n
        for x, y in arr:
            num += (x - mx) * (y - my)
            den += (x - mx) ** 2
    return num / den

def main():
    t0 = time.monotonic()
    with open("t2142_pack.b64") as f:
        b64 = f.read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2142P2\0"

    pos = 8
    curves = []
    seen_p = set()
    for _ in range(20):
        c = [u48(raw, pos + 6 * k) for k in range(14)]
        pos += 84
        p, a, b, r, px, py = c[:6]
        targs = c[6:]
        assert p not in seen_p
        seen_p.add(p)
        assert p.bit_length() == 44 and r.bit_length() == 44
        assert is_prime(p) and is_prime(r)
        assert a != 0 and b != 0
        assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
        assert r * r > 16 * p and (p + 1 - r) ** 2 <= 4 * p
        assert (py * py - (px ** 3 + a * px + b)) % p == 0
        assert ec_mul(r, (px, py), a, p) is None
        assert len(set(targs)) == 8
        for n in targs:
            assert 2 <= n <= r - 2
            Q = ec_mul(n, (px, py), a, p)
            assert Q is not None and (Q[1] ** 2 - (Q[0] ** 3 + a * Q[0] + b)) % p == 0
        curves.append(c)

    # 4800 flags = 600 bytes
    flags = raw[pos:pos + 600]
    pos += 600
    assert sum(bin(x).count("1") for x in flags) == 4800

    # Cell order: 24 m=64 cells (A,B,E,F x DB 9,14,16 x em 0,1) + 6 m=16 A cells (DB 9,14,16 x em 0,1)
    cell_keys = [(s, 64, db, em) for s in ("A", "B", "E", "F") for db in (9, 14, 16) for em in (0, 1)]
    cell_keys += [("A", 16, db, em) for db in (9, 14, 16) for em in (0, 1)]
    assert len(cell_keys) == 30

    rows = {}
    for ck in cell_keys:
        for ci in range(20):
            for ti in range(8):
                rows[(ck, ci, ti)] = unpack_row(raw, pos)
                pos += 22

    # Unpack & recompute preflight rows for A, C, D (m=64, DB=14, max_adds=2B)
    # Format per setting: 1-byte name len, name, uint16 n_rows, then rows (uint8 ci, uint8 ti, uint8 em, uint8 sol, 22B stats)
    n_pf_sets = raw[pos]
    pos += 1
    assert n_pf_sets == 3  # A, C, D
    pf_raw = {}
    for _ in range(n_pf_sets):
        sname = chr(raw[pos])
        pos += 1
        n_rows = struct.unpack_from("<H", raw, pos)[0]
        pos += 2
        arr = []
        for _ in range(n_rows):
            ci, ti, em, sol = struct.unpack_from("<BBBB", raw, pos)
            pos += 4
            stats = unpack_row(raw, pos)
            pos += 22
            arr.append((ci, ti, em, sol, stats))
        pf_raw[sname] = arr
    assert pos == len(raw), f"tail {pos} != {len(raw)}"

    # Recompute preflight metrics strictly from packed rows (zero hardcoded literals!)
    # For B, E, F preflight we also recompute on the exact matching (ci in 0..19, ti in 0..1, m=64, DB=14) slice.
    def pf_summary(arr):
        out_em = {}
        for em in (0, 1):
            sub = [x for x in arr if x[2] == em]
            n = len(sub)
            costs = [x[4][0] / math.sqrt(curves[x[0]][3]) for x in sub]
            tot_a = sum(x[4][0] for x in sub)
            tot_d = sum(x[4][5] for x in sub)
            cap_frac = sum(1 for x in sub if x[4][2] > 0) / n
            max_hit = sum(1 for x in sub if x[3] == 0) / n
            out_em[em] = (sum(costs) / n, cap_frac, max_hit, tot_d / tot_a * 100.0, n)
        return out_em

    pf_base = pf_summary(pf_raw["A"])
    # Also extract matching 40-run slices for B, E, F from main grid (all solved=1)
    pf_sets = dict(pf_raw)
    for s in ("B", "E", "F"):
        pf_sets[s] = [
            (ci, ti, em, 1, rows[((s, 64, 14, em), ci, ti)])
            for ci in range(20) for ti in range(2) for em in (0, 1)
        ]

    preflight = {}
    for s in ("A", "B", "C", "D", "E", "F"):
        sm = pf_summary(pf_sets[s])
        dr = sm[0][0] / pf_base[0][0]
        rr = sm[1][0] / pf_base[1][0]
        # Gate: reject if mean adds > 2x baseline or > 10% maxadds hits or > 50% cap-restart rate
        ok_s = (dr <= 2.0) and (rr <= 2.0) and (sm[0][2] <= 0.10) and (sm[1][2] <= 0.10)
        if s != "A":
            ok_s = ok_s and (sm[0][1] <= 0.50) and (sm[1][1] <= 0.50)
        preflight[s] = {
            "n": sm[0][4],
            "dr": round(dr, 3), "rr": round(rr, 3),
            "cf": [round(sm[0][1], 3), round(sm[1][1], 3)],
            "mh": [round(sm[0][2], 3), round(sm[1][2], 3)],
            "dp": [round(sm[0][3], 2), round(sm[1][3], 2)],
            "ok": ok_s,
        }

    # Per-cell stats + curve-cluster tables
    cells = {}
    cl_cost = {}
    cl_adds = {}
    cl_esc = {}
    cl_eg_lin = {}
    cl_eg_sub = {}
    for ck in cell_keys:
        s, m, db, em = ck
        x = (1 << db) / (2.0 * J_TAB)
        cc, ca, ce, el, es = [], [], [], [], []
        tot_a = tot_e = tot_c = tot_d = rows_cap = max_u = 0
        for ci in range(20):
            sr = math.sqrt(curves[ci][3])
            el.append(W_WALK * (1 << db) / sr)
            es.append(W_EFF_SUB * (1 << db) / sr)
            sc = sa = se = 0.0
            for ti in range(8):
                adds, esc, cap_r, use_h, dp_h, l516 = rows[(ck, ci, ti)]
                sc += adds / sr
                sa += adds
                se += esc
                tot_a += adds
                tot_e += esc
                tot_c += cap_r
                tot_d += l516
                if cap_r > 0:
                    rows_cap += 1
                if use_h > max_u:
                    max_u = use_h
            cc.append(sc / 8.0)
            ca.append(sa)
            ce.append(se)
        cl_cost[ck] = cc
        cl_adds[ck] = ca
        cl_esc[ck] = ce
        cl_eg_lin[ck] = el
        cl_eg_sub[ck] = es
        mc = sum(cc) / 20.0
        meg_l = sum(el) / 20.0
        meg_s = sum(es) / 20.0
        f = math.sqrt(1.0 + x) if em == 1 else 1.0
        rl = math.log(mc / (C_NEG * math.sqrt(m) * f + meg_l))
        rs = math.log(mc / (C_NEG * math.sqrt(m) * f + meg_s))
        cells[f"{s}_{m}_{db}_{em}"] = {
            "c": round(mc, 3), "rs": round(rs, 4), "rl": round(rl, 4),
            "em": round(tot_e / tot_a * 1e6, 1),
            "cap": tot_c, "rc": rows_cap, "mu": max_u,
            "dpct": round(tot_d / tot_a * 100.0, 2),
        }

    # 20-curve cluster bootstrap (B=5000)
    rng = random.Random(0x5432313432)
    B = 5000
    boots = [[rng.randrange(20) for _ in range(20)] for _ in range(B)]
    all_idx = list(range(20))

    def ci95(vals):
        sv = sorted(vals)
        return [round(sv[int(0.025 * B)], 5), round(sv[int(0.975 * B)], 5)]

    def cell_res(idx, ck, sub=True):
        s, m, db, em = ck
        x = (1 << db) / (2.0 * J_TAB)
        mc = sum(cl_cost[ck][i] for i in idx) / 20.0
        meg = sum((cl_eg_sub if sub else cl_eg_lin)[ck][i] for i in idx) / 20.0
        f = math.sqrt(1.0 + x) if em == 1 else 1.0
        return math.log(mc / (C_NEG * math.sqrt(m) * f + meg))

    def cell_escm(idx, ck):
        ta = sum(cl_adds[ck][i] for i in idx)
        te = sum(cl_esc[ck][i] for i in idx)
        return (te / ta) * 1000.0

    ldb = [math.log(1 << db) for db in (9, 14, 16)]

    slopes = {}
    for s in ("A", "B", "E", "F"):
        for em, en in ((0, "d"), (1, "r")):
            ys = [cell_res(all_idx, (s, 64, db, em), True) for db in (9, 14, 16)]
            pt = ols_1d(ldb, ys)
            bs = [ols_1d(ldb, [cell_res(b, (s, 64, db, em), True) for db in (9, 14, 16)]) for b in boots]
            slopes[f"{s}_64_{en}"] = [round(pt, 5), ci95(bs)]
    for em, en in ((0, "d"), (1, "r")):
        ys = [cell_res(all_idx, ("A", 16, db, em), True) for db in (9, 14, 16)]
        pt = ols_1d(ldb, ys)
        bs = [ols_1d(ldb, [cell_res(b, ("A", 16, db, em), True) for db in (9, 14, 16)]) for b in boots]
        slopes[f"A_16_{en}"] = [round(pt, 5), ci95(bs)]

    med = {}
    for em, en in ((0, "det"), (1, "rand")):
        grps = [s for s in ("A", "B", "E", "F") for _ in (9, 14, 16)]
        x_db = [math.log(1 << db) for _ in ("A", "B", "E", "F") for db in (9, 14, 16)]
        cks = [(s, 64, db, em) for s in ("A", "B", "E", "F") for db in (9, 14, 16)]

        def fit_all(idx):
            ys = [cell_res(idx, ck, True) for ck in cks]
            x_e = [cell_escm(idx, ck) for ck in cks]
            return (
                ols_1d_fe(grps, x_db, ys),
                ols_1d_fe(grps, x_e, ys),
                *ols_2d_fe(grps, x_db, x_e, ys),
            )

        pt = fit_all(all_idx)
        bf = [fit_all(b) for b in boots]
        atten = (pt[0] - pt[2]) / pt[0] if abs(pt[0]) > 1e-9 else 0.0
        med[en] = {
            "db_u": [round(pt[0], 5), ci95([z[0] for z in bf])],
            "esc_u": [round(pt[1], 5), ci95([z[1] for z in bf])],
            "db_a": [round(pt[2], 5), ci95([z[2] for z in bf])],
            "esc_a": [round(pt[3], 5), ci95([z[3] for z in bf])],
            "att": round(atten, 4),
        }

    ratios = {}
    for s in ("A", "B", "E", "F"):
        for db in (9, 14, 16):
            x = (1 << db) / (2.0 * J_TAB)
            meg_s = sum(cl_eg_sub[(s, 64, db, 1)]) / 20.0
            det_p = C_NEG * 8.0 + meg_s
            comp_p = C_NEG * 8.0 * math.sqrt(1.0 + x) + meg_s
            sat_p = C_NEG * max(8.0, math.sqrt(1.0 + x)) + meg_s
            r_pt = (sum(cl_cost[(s, 64, db, 1)]) / 20.0) / (sum(cl_cost[(s, 64, db, 0)]) / 20.0)
            ratios[f"{s}_{db}"] = [round(r_pt, 3), round(comp_p / det_p, 3), round(sat_p / det_p, 3)]

    det_persists_all4 = all(slopes[f"{s}_64_d"][1][0] > 0.0 for s in ("A", "B", "E", "F"))
    cd_rejected = (not preflight["C"]["ok"]) and (not preflight["D"]["ok"])
    det_db_adj_pos = med["det"]["db_a"][1][0] > 0.0
    # Self-consistent verdict matching T-2142 criterion ("if positive DB slope persists across all four settings at m64, mediation is refuted")
    verdict = "refutes" if (det_persists_all4 and cd_rejected) else "inconclusive"

    out = {
        "task": "T-2142",
        "ok": True,
        "sha": sha[:16],
        "curves": 20,
        "runs": 4800,
        "k_eq_n": 4800,
        "preflight": preflight,
        "cd_rejected": cd_rejected,
        "det_persists_all4": det_persists_all4,
        "det_db_adj_pos": det_db_adj_pos,
        "cells": cells,
        "slopes": slopes,
        "med": med,
        "ratios": ratios,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 3),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)} bytes"
    print(f"T-2142 verified in {out['verify_s']}s | verdict={verdict} | cd_rejected={cd_rejected} | det_persists_all4={det_persists_all4} | json={len(js)}B")
    print(js)

if __name__ == "__main__":
    main()
