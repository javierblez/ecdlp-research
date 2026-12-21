#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-1856 (quiet P-core-0 G6 wall-clock DP density optimum)."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
DBS = (2, 4, 6, 8, 10, 12, 14)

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

def ec_add_j0(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul_j0(k, P, p):
    res = None
    cur = P
    while k:
        if k & 1:
            res = ec_add_j0(res, cur, p)
        cur = ec_add_j0(cur, cur, p)
        k >>= 1
    return res

def u56(buf, off):
    return int.from_bytes(buf[off:off + 7], "little")

def u48(buf, off):
    return int.from_bytes(buf[off:off + 6], "little")

def unpack_main(buf, off):
    # adds(6), k(7), wns(6), cns(6), resb(4), dpe(4), dph(4), esc(4), capr(2), useh(2) = 45 bytes
    adds = u48(buf, off)
    k = u56(buf, off + 6)
    wns = u48(buf, off + 13)
    cns = u48(buf, off + 19)
    resb, dpe, dph, esc, capr, useh = struct.unpack_from("<IIIIHH", buf, off + 25)
    return adds, k, wns, cns, resb, dpe, dph, esc, capr, useh

def iqr(vals):
    sv = sorted(vals)
    n = len(sv)
    return [sv[n // 4], sv[(3 * n) // 4]]

def main():
    t0 = time.monotonic()
    with open("t1856_pack.b64") as f:
        b64 = f.read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T1856P1\0"

    pos = 8
    curves = []
    qmap = {}
    seen_p = set()
    for ci in range(40):
        bits, c = struct.unpack_from("<BH", raw, pos)
        pos += 3
        p = u56(raw, pos); b = u56(raw, pos + 7); r = u56(raw, pos + 14)
        px = u56(raw, pos + 21); py = u56(raw, pos + 28)
        beta = u56(raw, pos + 35); lam = u56(raw, pos + 42)
        pos += 49
        targs = [u56(raw, pos + 7 * ti) for ti in range(8)]
        pos += 56
        assert bits in (44, 48) and p == (1 << bits) - c and p % 3 == 1
        assert p not in seen_p
        seen_p.add(p)
        assert is_prime(p) and is_prime(r) and r * r > 16 * p and (p + 1 - r) ** 2 <= 4 * p
        P = (px, py)
        assert (py * py - (px ** 3 + b)) % p == 0
        assert ec_mul_j0(r, P, p) is None
        assert beta != 1 and pow(beta, 3, p) == 1
        assert lam != 1 and pow(lam, 3, r) == 1
        assert ec_mul_j0(lam, P, p) == ((beta * px) % p, py)
        for ti, n in enumerate(targs):
            assert 2 <= n <= r - 2
            qmap[(ci, ti)] = ec_mul_j0(n, P, p)
        curves.append((bits, c, p, b, r, P, beta, lam, targs))

    # Primary 4480 rows: 40 curves x 8 targets x 7 DBs x 2 escapes
    main_rows = {}
    scalars_ok = 0
    cpu_wall_ratios = []
    for ci in range(40):
        bits, _, p, _, r, P, _, _, targs = curves[ci]
        for ti in range(8):
            sec = targs[ti]
            Q_exp = qmap[(ci, ti)]
            for db in DBS:
                for em in (0, 1):
                    row = unpack_main(raw, pos)
                    pos += 45
                    adds, k, wns, cns, resb, dpe, dph, esc, capr, useh = row
                    assert k == sec
                    assert ec_mul_j0(k, P, p) == Q_exp
                    scalars_ok += 1
                    cpu_wall_ratios.append(cns / wns if wns > 0 else 0.0)
                    main_rows[(bits, db, em, ci, ti)] = row

    # Isolated DP-replay rows (560 = 40 curves x 1 target x 7 DBs x 2 escapes)
    # adds(6), wns(6), dpns(6), resb(4) = 22 bytes
    dp_rows = {}
    for ci in range(40):
        bits = curves[ci][0]
        for db in DBS:
            for em in (0, 1):
                adds = u48(raw, pos); wns = u48(raw, pos + 6); dpns = u48(raw, pos + 12)
                resb = struct.unpack_from("<I", raw, pos + 18)[0]
                pos += 22
                dp_rows.setdefault((bits, db, em), []).append((adds, wns, dpns, resb))

    # Repeat-dispersion rows (3 repeats x 20 48b curves x 1 target x 3 DBs x 2 escapes = 360 rows)
    # adds(6), wns(6), cns(6) = 18 bytes
    rep_rows = {}
    for rep in range(3):
        for ci in range(20, 40):
            for db in (2, 6, 12):
                for em in (0, 1):
                    adds = u48(raw, pos); wns = u48(raw, pos + 6); cns = u48(raw, pos + 12)
                    pos += 18
                    rep_rows.setdefault((db, em, rep), []).append((adds, wns, cns))
    assert pos == len(raw), f"tail {pos} != {len(raw)}"

    # Per-cell summary + curve-cluster tables for bootstrap optima
    cells = {}
    cl_wall = {}
    cl_adds = {}
    for bits in (44, 48):
        ci_rng = range(0, 20) if bits == 44 else range(20, 40)
        for db in DBS:
            for em in (0, 1):
                ws, ads, rbs, dpes, escs, caps = [], [], [], [], [], []
                cw, ca = [], []
                tot_a = tot_w = tot_c = 0
                for ci in ci_rng:
                    sr = math.sqrt(curves[ci][4])
                    sw = sa = 0.0
                    for ti in range(8):
                        adds, k, wns, cns, resb, dpe, dph, esc, capr, useh = main_rows[(bits, db, em, ci, ti)]
                        ws.append(wns / 1e6)
                        ads.append(adds / sr)
                        rbs.append(resb)
                        dpes.append(dpe)
                        escs.append(esc)
                        caps.append(capr)
                        sw += wns / 1e6
                        sa += adds / sr
                        tot_a += adds
                        tot_w += wns
                        tot_c += cns
                    cw.append(sw / 8.0)
                    ca.append(sa / 8.0)
                cl_wall[(bits, db, em)] = cw
                cl_adds[(bits, db, em)] = ca
                dpa = dp_rows[(bits, db, em)]
                dp_sh = sum(x[2] for x in dpa) / sum(x[1] for x in dpa)
                mc_w = sum(ws) / len(ws)
                mc_a = sum(ads) / len(ads)
                m_iqr = iqr(ws)
                cells[f"{bits}_{db}_{em}"] = {
                    "ms": round(mc_w, 2),
                    "iqr": [round(m_iqr[0], 1), round(m_iqr[1], 1)],
                    "sr": round(mc_a, 4),
                    "mps": round(tot_a / (tot_w / 1e9) / 1e6, 2),
                    "npa": round(tot_w / tot_a, 2),
                    "dp": round(dp_sh, 5),
                    "kb": round((sum(rbs) / len(rbs)) / 1024.0, 1),
                    "cw": round(tot_c / tot_w, 4),
                    "cap": sum(caps),
                }

    # Bootstrap 95% CIs on time-optimal DB and additions-optimal DB (20-curve cluster bootstrap, B=2000)
    rng = random.Random(0x5431383536424f4f)
    B = 2000
    boots = [[rng.randrange(20) for _ in range(20)] for _ in range(B)]
    optima = {}
    for bits in (44, 48):
        for em, en in ((0, "det"), (1, "rand")):
            t_best = min(DBS, key=lambda db: sum(cl_wall[(bits, db, em)]))
            a_best = min(DBS, key=lambda db: sum(cl_adds[(bits, db, em)]))
            t_b = sorted(min(DBS, key=lambda db: sum(cl_wall[(bits, db, em)][i] for i in b)) for b in boots)
            a_b = sorted(min(DBS, key=lambda db: sum(cl_adds[(bits, db, em)][i] for i in b)) for b in boots)
            # Additions rise from DB=8 to DB=14 (and DB=2 to DB=14)
            add_rise_8_14 = sum(cl_adds[(bits, 14, em)]) / sum(cl_adds[(bits, 8, em)])
            wall_ratio_best_2 = sum(cl_wall[(bits, 2, em)]) / sum(cl_wall[(bits, t_best, em)])
            optima[f"{bits}_{en}"] = {
                "t_opt": t_best,
                "t_ci": [t_b[int(0.025 * B)], t_b[int(0.975 * B)]],
                "a_opt": a_best,
                "a_ci": [a_b[int(0.025 * B)], a_b[int(0.975 * B)]],
                "add_rise_8_14": round(add_rise_8_14, 4),
                "wall_gain_vs_db2": round(wall_ratio_best_2, 4),
            }

    # Repeat-timing dispersion (CV of Madds/s across 3 repeats)
    disp = {}
    for db in (2, 6, 12):
        for em in (0, 1):
            rates = []
            for rep in range(3):
                arr = rep_rows[(db, em, rep)]
                rates.append(sum(x[0] for x in arr) / (sum(x[1] for x in arr) / 1e9) / 1e6)
            mr = sum(rates) / 3.0
            sd = (sum((v - mr) ** 2 for v in rates) / 2.0) ** 0.5
            disp[f"{db}_{em}"] = [round(mr, 2), round(sd / mr, 4), round(min(rates), 2), round(max(rates), 2)]

    cwr_s = sorted(cpu_wall_ratios)
    out = {
        "task": "T-1856",
        "ok": True,
        "sha": sha[:16],
        "curves_cert": 40,
        "runs": 4480,
        "scalars_ok": scalars_ok,
        "cw_min": round(cwr_s[0], 4),
        "cw_med": round(cwr_s[len(cwr_s) // 2], 4),
        "optima": optima,
        "disp": disp,
        "cells": cells,
        "verify_s": round(time.monotonic() - t0, 3),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print(f"T-1856 verified in {out['verify_s']}s | scalars={scalars_ok}/4480 | cw_med={out['cw_med']} | optima={optima} | json={len(js)}B")
    print(js)

if __name__ == "__main__":
    main()
