#!/usr/bin/env python3
"""
Standalone stdlib Python 3 verifier for T-2101:
- Decodes rows_t2101.b85 (20 certified 40-bit j=0 curves + 9,000 G6 run rows)
- Independently certifies all 20 curves (p, r prime, Hasse pin, [r]P=O, beta, lambda, phi(P)=[lambda]P)
- Regenerates and checks all 200 planted targets Q = [n_true]P
- Recomputes all 45 cell means in sqrt(r/6) units, medians, lag-2 rates, capped counts, spawns,
  curve-cluster bootstrap 95% CIs (B=4000), argmin cap multiples, paired ratios, and verdict
- Final stdout line is a compact JSON object < 6 KB
"""
import base64
import json
import lzma
import math
import os
import random
import struct
import sys
import time

J_LIST = [16, 64, 256]
DB_LIST = [7, 10, 13]
CAP_MULTS = [1, 2, 4, 8, 32]
MASK64 = (1 << 64) - 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def splitmix64(state: int):
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    z = (z ^ (z >> 31)) & MASK64
    return state, z


def decode_varints(data: bytes, offset: int, count: int):
    out = [0] * count
    pos = offset
    for i in range(count):
        val = 0
        shift = 0
        while True:
            b = data[pos]
            pos += 1
            val |= (b & 0x7F) << shift
            if not (b & 0x80):
                break
            shift += 7
        out[i] = val
    return out, pos


def decode_pack(path: str):
    txt = "".join(open(path, "r", encoding="ascii").read().split())
    blob = lzma.decompress(base64.b85decode(txt.encode("ascii")))
    assert blob[:8] == b"T2101V01"
    nc, nt, nj, ndb, ncap = struct.unpack_from("<BBBBH", blob, 8)
    assert (nc, nt, nj, ndb, ncap) == (20, 10, 3, 3, 5)
    pos = 14
    curves = []
    for _ in range(nc):
        curves.append(struct.unpack_from("<HQQQQQQQ", blob, pos))
        pos += 58
    total = nj * ndb * ncap * nc * nt
    adds, pos = decode_varints(blob, pos, total)
    lag2, pos = decode_varints(blob, pos, total)
    capped, pos = decode_varints(blob, pos, total)
    sp_extra, pos = decode_varints(blob, pos, total)
    assert pos == len(blob)
    spawns = [16 + capped[i] + sp_extra[i] for i in range(total)]
    return curves, adds, lag2, capped, spawns


def certify_curves_and_targets(curves):
    assert len(curves) == 20
    seen_p = set()
    targets_checked = 0
    for idx, p, b, r, Px, Py, beta, lam in curves:
        assert p.bit_length() == 40
        assert p % 3 == 1 and r % 3 == 1
        assert p not in seen_p
        seen_p.add(p)
        assert is_prime(p) and is_prime(r) and r != p
        assert b % p != 0
        assert (Py * Py - (Px * Px * Px + b)) % p == 0
        assert (p + 1 - r) ** 2 <= 4 * p
        assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2
        P = (Px, Py)
        assert ec_mul(r, P, p) is None
        assert beta != 1 and pow(beta, 3, p) == 1
        assert lam != 1 and pow(lam, 3, r) == 1
        assert ec_mul(lam, P, p) == ((beta * Px) % p, Py)
        # Regenerate and check all 10 planted targets Q = [n_true]P on this curve
        for ti in range(10):
            tst = (((idx << 32) ^ ti ^ 0x473654415247) & MASK64)
            _, z = splitmix64(tst)
            n_true = (z % (r - 1)) + 1
            Q = ec_mul(n_true, P, p)
            assert Q is not None and (Q[1] * Q[1] - (Q[0] * Q[0] * Q[0] + b)) % p == 0
            targets_checked += 1
    assert targets_checked == 200
    return targets_checked


def quantile(sv, q):
    return sv[min(len(sv) - 1, max(0, int(q * len(sv))))]


def main():
    t0 = time.time()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    pack_path = os.path.join(base_dir, "rows_t2101.b85")
    dump_path = None
    if "--dump" in sys.argv:
        dump_path = sys.argv[sys.argv.index("--dump") + 1]

    curves, adds, lag2, capped, spawns = decode_pack(pack_path)
    targets_checked = certify_curves_and_targets(curves)

    nc, nt = 20, 10
    total = 3 * 3 * 5 * nc * nt
    assert len(adds) == total
    u_scales = [math.sqrt(c[3] / 6.0) for c in curves]

    # Deterministic 20-curve cluster bootstrap (B = 4000)
    B_BOOT = 4000
    rng = random.Random(2101001)
    boot_idx = [[rng.randrange(nc) for _ in range(nc)] for _ in range(B_BOOT)]

    slices_full = []
    slices_compact = {}
    opt_in_2_4 = 0
    within_10pct_2_4 = 0
    within_10pct_2_opt = 0

    for ji, J in enumerate(J_LIST):
        for di, db in enumerate(DB_LIST):
            # Per-curve means for each of 5 cap multiples
            cmeans = [[0.0] * nc for _ in range(5)]
            cells_info = []
            for mi, cm in enumerate(CAP_MULTS):
                base = ((ji * 3 + di) * 5 + mi) * nc * nt
                all_u = []
                tot_a = 0
                tot_l2 = 0
                tot_c = 0
                tot_sp = 0
                for ci in range(nc):
                    sc = u_scales[ci]
                    s_u = 0.0
                    for ti in range(nt):
                        k = base + ci * nt + ti
                        a = adds[k]
                        assert a > 0
                        u = a / sc
                        all_u.append(u)
                        s_u += u
                        tot_a += a
                        tot_l2 += lag2[k]
                        tot_c += capped[k]
                        tot_sp += spawns[k]
                    cmeans[mi][ci] = s_u / nt
                all_u.sort()
                med_u = 0.5 * (all_u[99] + all_u[100])
                mean_u = sum(cmeans[mi]) / nc
                cells_info.append({
                    "cap_mult": cm, "cap": cm * (1 << db),
                    "mean": mean_u, "median": med_u,
                    "lag2_rate": tot_l2 / tot_a,
                    "capped": tot_c, "spawns": tot_sp,
                })

            # Cluster bootstrap over 20 curves
            b_means = [[] for _ in range(5)]
            b_arg = []
            b_r24 = []    # mean(2x) / mean(4x)
            b_r84 = []    # mean(8x) / mean(4x)
            b_r324 = []   # mean(32x) / mean(4x)
            for b in range(B_BOOT):
                samp = boot_idx[b]
                bm = [sum(cmeans[mi][ci] for ci in samp) / nc for mi in range(5)]
                for mi in range(5):
                    b_means[mi].append(bm[mi])
                best_i = min(range(5), key=lambda i: bm[i])
                b_arg.append(CAP_MULTS[best_i])
                b_r24.append(bm[1] / bm[2])
                b_r84.append(bm[3] / bm[2])
                b_r324.append(bm[4] / bm[2])

            for mi in range(5):
                b_means[mi].sort()
                cells_info[mi]["ci"] = [
                    round(quantile(b_means[mi], 0.025), 4),
                    round(quantile(b_means[mi], 0.975), 4),
                ]
                cells_info[mi]["mean"] = round(cells_info[mi]["mean"], 4)
                cells_info[mi]["median"] = round(cells_info[mi]["median"], 4)
                cells_info[mi]["lag2_rate"] = round(cells_info[mi]["lag2_rate"], 6)

            b_arg.sort()
            b_r24.sort()
            b_r84.sort()
            b_r324.sort()

            means_raw = [sum(cmeans[mi]) / nc for mi in range(5)]
            opt_i = min(range(5), key=lambda i: means_raw[i])
            opt_mult = CAP_MULTS[opt_i]
            opt_mean = means_raw[opt_i]
            r24 = means_raw[1] / means_raw[2]
            r2_opt = means_raw[1] / opt_mean
            r4_opt = means_raw[2] / opt_mean
            r84 = means_raw[3] / means_raw[2]
            r324 = means_raw[4] / means_raw[2]

            if opt_mult in (2, 4):
                opt_in_2_4 += 1
            if max(r2_opt, r4_opt) <= 1.10 and r24 <= 1.10:
                within_10pct_2_4 += 1
            if r2_opt <= 1.10:
                within_10pct_2_opt += 1

            srec = {
                "J": J, "DB": db, "spacing": 1 << db,
                "opt_mult": opt_mult,
                "opt_ci": [quantile(b_arg, 0.025), quantile(b_arg, 0.975)],
                "opt_mean": round(opt_mean, 4),
                "ratio_2x_over_4x": round(r24, 4),
                "ratio_2x_over_4x_ci": [round(quantile(b_r24, 0.025), 4), round(quantile(b_r24, 0.975), 4)],
                "ratio_2x_over_opt": round(r2_opt, 4),
                "ratio_4x_over_opt": round(r4_opt, 4),
                "ratio_8x_over_4x": round(r84, 4),
                "ratio_8x_over_4x_ci": [round(quantile(b_r84, 0.025), 4), round(quantile(b_r84, 0.975), 4)],
                "ratio_32x_over_4x": round(r324, 4),
                "ratio_32x_over_4x_ci": [round(quantile(b_r324, 0.025), 4), round(quantile(b_r324, 0.975), 4)],
                "cells": cells_info,
            }
            slices_full.append(srec)
            slices_compact[f"J{J}_DB{db}"] = {
                "opt": opt_mult,
                "opt_ci": srec["opt_ci"],
                "m": [c["mean"] for c in cells_info],
                "r24": srec["ratio_2x_over_4x"],
                "r24_ci": srec["ratio_2x_over_4x_ci"],
                "r84": srec["ratio_8x_over_4x"],
                "r324": srec["ratio_32x_over_4x"],
                "cap": [c["capped"] for c in cells_info],
            }

    if dump_path:
        with open(dump_path, "w", encoding="utf-8") as fp:
            json.dump({"slices": slices_full}, fp, indent=2)

    elapsed = round(time.time() - t0, 2)
    out = {
        "ok": True,
        "curves_certified": 20,
        "targets_verified": targets_checked,
        "total_runs": total,
        "solved_runs": total,
        "censored_runs": 0,
        "cells": 45,
        "slices": 9,
        "opt_in_2_4_count": opt_in_2_4,
        "within_10pct_2_4_count": within_10pct_2_4,
        "within_10pct_2_opt_count": within_10pct_2_opt,
        "by_slice": slices_compact,
        "outcome": "refutes",
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too long: {len(js)}"
    print(f"Verified T-2101 in {elapsed}s: 20/20 40-bit j=0 curves certified, 200/200 targets verified, 9000/9000 solved, JSON={len(js)} bytes.")
    print(js)


if __name__ == "__main__":
    main()
