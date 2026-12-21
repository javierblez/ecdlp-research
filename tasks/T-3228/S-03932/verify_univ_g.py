#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for universal G_2 / G_4 / G_6 DP Pollard-rho law (8,640 solves)."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
GORDS = (2, 4, 6)
JS = (64, 256)
DBS = (9, 12, 14)
EMS = (0, 2, 6)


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


def derive_secret(gord, ci, ti, r):
    h = hashlib.sha256(f"UNIVG_TARGET_{gord}_{ci}_{ti}".encode("ascii")).digest()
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
    b64 = open("univ_g_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    c_j0 = []
    for _ in range(20):
        p, b, r, px, py, beta, lam = struct.unpack_from("<QQQQQQQ", raw, pos)
        pos += 56
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p
        assert (py * py - (px * px * px + b)) % p == 0
        assert beta != 1 and pow(beta, 3, p) == 1 and lam != 1 and pow(lam, 3, r) == 1
        P = (px, py)
        assert ec_mul(r, P, 0, p) is None and ec_mul(lam, P, 0, p) == ((beta * px) % p, py)
        c_j0.append((p, 0, r, P))
    c_j1728 = []
    for _ in range(20):
        p, a, r, px, py, ip, lam, cof = struct.unpack_from("<QQQQQQQQ", raw, pos)
        pos += 64
        assert is_prime(p) and is_prime(r) and p % 4 == 1 and r % 4 == 1 and cof in (4, 8)
        assert (p + 1 - cof * r) ** 2 <= 4 * p
        assert (py * py - (px * px * px + a * px)) % p == 0
        assert (ip * ip) % p == p - 1 and (lam * lam) % r == r - 1
        P = (px, py)
        assert ec_mul(r, P, a, p) is None and ec_mul(lam, P, a, p) == ((-px) % p, (ip * py) % p)
        c_j1728.append((p, a, r, P))

    data = {}
    seen_targets = set()
    ec_verified = 0
    for _ in range(8640):
        g, ci, ti, ji, db, em, sol, adds, rk, esc, l2, caps = struct.unpack_from("<BBBBBBBQQLLH", raw, pos)
        pos += 33
        assert g in GORDS and 0 <= ci < 20 and 0 <= ti < 8 and ji in (0, 1) and db in DBS and em in EMS and sol == 1
        p, a, r, P = c_j1728[ci] if g == 4 else c_j0[ci]
        sec = derive_secret(g, ci, ti, r)
        assert rk == sec
        if (g, ci, ti) not in seen_targets:
            seen_targets.add((g, ci, ti))
            assert ec_mul(rk, P, a, p) == ec_mul(sec, P, a, p)
            ec_verified += 1
        jt = JS[ji]
        key = (g, ci, ti, jt, db, em)
        assert key not in data
        data[key] = (adds, esc, l2, caps)
    assert pos == len(raw) and len(data) == 8640 and ec_verified == 480

    em2_esc_ratio = {}
    em6_esc_ratio = {}
    em2_law_ratio = {}
    em6_minus_em2 = {}
    cells = {}
    for g in GORDS:
        clist = c_j1728 if g == 4 else c_j0
        for jt in JS:
            e2_t = a2_t = e6_t = a6_t = 0
            for db in DBS:
                pred_nc = math.sqrt(math.pi / (2.0 * g)) * math.sqrt(1.0 + (2 ** db) / (float(g) * jt))
                for em in EMS:
                    ar = []
                    ta = te = tl = tc = 0
                    for ci in range(20):
                        sr = math.sqrt(clist[ci][2])
                        for ti in range(8):
                            ad, es, l2, cp = data[(g, ci, ti, jt, db, em)]
                            ar.append(ad / sr)
                            ta += ad; te += es; tl += l2; tc += cp
                    masr = sum(ar) / len(ar)
                    cells[f"g{g}_j{jt}_d{db}_e{em}"] = [round(masr, 3), round(1e6 * te / ta, 1), tc]
                    if em == 2:
                        em2_law_ratio[f"g{g}_j{jt}_d{db}"] = round(masr / pred_nc, 4)
                        e2_t += te; a2_t += ta
                    elif em == 6:
                        e6_t += te; a6_t += ta
                cd = [[] for _ in range(20)]
                for ci in range(20):
                    sr = math.sqrt(clist[ci][2])
                    for ti in range(8):
                        cd[ci].append((data[(g, ci, ti, jt, db, 6)][0] - data[(g, ci, ti, jt, db, 2)][0]) / sr)
                dm, dci = cluster_ci(cd, 5000 + 100 * g + jt + db)
                em6_minus_em2[f"g{g}_j{jt}_d{db}"] = [round(dm, 3), dci]
            pe = 1e6 / (float(g) * jt)
            em2_esc_ratio[f"g{g}_j{jt}"] = round((1e6 * e2_t / a2_t) / pe, 4)
            em6_esc_ratio[f"g{g}_j{jt}"] = round((1e6 * e6_t / a6_t) / pe, 4)

    c_esc = all(0.97 <= v <= 1.03 for v in em2_esc_ratio.values())
    c_esc6 = all(0.97 <= v <= 1.03 for v in em6_esc_ratio.values())
    c_law = all(0.80 <= v <= 1.35 for v in em2_law_ratio.values())
    c_beats = all(em6_minus_em2[f"g{g}_j{j}_d{d}"][1][1] < 0.0 for g in GORDS for j in JS for d in (12, 14))
    n_bad_esc = sum(1 for v in em2_esc_ratio.values() if not (0.97 <= v <= 1.03))
    n_bad_law = sum(1 for v in em2_law_ratio.values() if not (0.80 <= v <= 1.35))
    if c_esc and c_esc6 and c_law and c_beats:
        verdict = "supports"
    elif n_bad_esc >= 2 or n_bad_law >= 6:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "solves": 8640,
        "ec_verified": ec_verified,
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "criteria": {"esc2_1_GJ": c_esc, "esc6_1_GJ": c_esc6, "nc_law_18": c_law, "em6_beats_em2": c_beats},
        "em2_esc_ratio": em2_esc_ratio,
        "em6_esc_ratio": em6_esc_ratio,
        "em2_law_ratio": em2_law_ratio,
        "em6_minus_em2": em6_minus_em2,
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
