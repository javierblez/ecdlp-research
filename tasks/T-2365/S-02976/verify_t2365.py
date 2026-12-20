#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2365:
Does full-Markov-state (x_t..x_{t-3}, pend_esc) lag-6/8 ring-buffer respawn
achieve 0% FP and match Brent within 1% at DB=24?

Independently certifies all 20 56-bit j=0 curves, all 100 public targets Q,
all 400/400 recovered scalars via [k]P == Q, all 4 x 8,192-step Python vs C
traces across both arms (including live lag-6/8 and 3-tier Brent respawns),
and all paired work / respawn-rate ratios with 20-curve cluster bootstrap CIs.
"""
import base64
import csv
import hashlib
import io
import json
import lzma
import math
import random
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FREEZE_PATH = HERE / "freeze_t2365.json"
DATA_PATH = HERE / "data_t2365.lzma.b64"
MASK64 = (1 << 64) - 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def ec_add(p: int, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(p: int, k: int, P):
    acc = None
    base = P
    while k > 0:
        if k & 1:
            acc = ec_add(p, acc, base)
        base = ec_add(p, base, base)
        k >>= 1
    return acc


class SplitMix64:
    def __init__(self, seed: int):
        self.s = seed & MASK64

    def next_u64(self) -> int:
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def next_mod(self, n: int) -> int:
        lim = MASK64 - (MASK64 % n)
        while True:
            v = self.next_u64()
            if v < lim:
                return v % n


def part_idx(x: int, j_mask: int) -> int:
    z = (x * 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & j_mask


def py_trace_walk(curve: dict, target: dict, j_size: int, db: int, mode: int, steps: int):
    W = 32
    p, r = curve["p"], curve["r"]
    P = (curve["px"], curve["py"])
    Q = (target["qx"], target["qy"])
    seed = target["seed"]
    j_mask = j_size - 1
    dp_mask = (1 << db) - 1
    cap_limit = 40 << db

    tab_rng = SplitMix64(seed ^ 0x517CC1B727220A95)
    start_rng = SplitMix64(seed ^ 0xA5A5A5A55A5A5A5A)
    esc_rng = SplitMix64(seed ^ 0x123456789ABCDEF0)

    jx, jy, ja, jb = [], [], [], []
    for _ in range(j_size):
        while True:
            a = 1 + tab_rng.next_mod(r - 1)
            b = 1 + tab_rng.next_mod(r - 1)
            pt = ec_add(p, ec_mul(p, a, P), ec_mul(p, b, Q))
            if pt is not None:
                jx.append(pt[0])
                jy.append(pt[1])
                ja.append(a)
                jb.append(b)
                break

    def fold(y, a, b):
        if y & 1:
            return (p - y, 0 if a == 0 else r - a, 0 if b == 0 else r - b)
        return (y, a, b)

    def spawn(rng):
        while True:
            a = 1 + rng.next_mod(r - 1)
            b = 1 + rng.next_mod(r - 1)
            pt = ec_add(p, ec_mul(p, a, P), ec_mul(p, b, Q))
            if pt is not None:
                yf, af, bf = fold(pt[1], a, b)
                return pt[0], yf, af, bf

    wx = [0] * W
    wy = [0] * W
    wa = [0] * W
    wb = [0] * W
    h = [[MASK64] * 12 for _ in range(W)]
    pe_hist = [0] * W
    pend_esc = [False] * W
    since_dp = [0] * W
    in_trap = [0] * W
    b1 = [None] * W
    b2 = [None] * W
    b3 = [None] * W

    def reset_brent(w):
        st = (wx[w], h[w][1], h[w][2], h[w][3], pend_esc[w])
        b1[w] = [1, 0, st]
        b2[w] = [1, 0, st]
        b3[w] = [1, 0, st]

    def reset_w(w, rng):
        x, y, a, b = spawn(rng)
        wx[w], wy[w], wa[w], wb[w] = x, y, a, b
        h[w] = [x] + [MASK64] * 11
        pe_hist[w] = 0
        pend_esc[w] = False
        since_dp[w] = 0
        in_trap[w] = 0
        reset_brent(w)

    for w in range(W):
        reset_w(w, start_rng)

    dp_map = {}
    adds = 0
    trace_xor = 0
    lag68_cnt = 0
    brent_cnt = 0
    while adds < steps:
        nx = [0] * W
        ny = [0] * W
        na = [0] * W
        nb = [0] * W
        for w in range(W):
            base = part_idx(wx[w], j_mask)
            if pend_esc[w]:
                pend_esc[w] = False
                k = (base + 1) & j_mask
            else:
                k = base
            pt = ec_add(p, (wx[w], wy[w]), (jx[k], jy[k]))
            if pt is None:
                nx[w] = MASK64
            else:
                a3 = (wa[w] + ja[k]) % r
                b3_v = (wb[w] + jb[k]) % r
                yf, af, bf = fold(pt[1], a3, b3_v)
                nx[w], ny[w], na[w], nb[w] = pt[0], yf, af, bf
        for w in range(W):
            adds += 1
            xr = nx[w]
            rot = ((trace_xor << 7) | (trace_xor >> 57)) & MASK64
            trace_xor = (rot ^ xr ^ ((adds << 1) & MASK64)) & MASK64
            if xr == MASK64:
                reset_w(w, esc_rng)
                continue
            wx[w], wy[w], wa[w], wb[w] = xr, ny[w], na[w], nb[w]
            since_dp[w] += 1
            if (xr & dp_mask) == 0:
                since_dp[w] = 0
                if xr not in dp_map:
                    dp_map[xr] = (wa[w], wb[w])
            if since_dp[w] >= cap_limit:
                reset_w(w, esc_rng)
                continue
            hit24 = xr in (h[w][1], h[w][2], h[w][3])
            h[w] = [xr] + h[w][:11]
            pe_hist[w] = ((pe_hist[w] << 1) | (1 if hit24 else 0)) & 0xFFF
            if hit24:
                pend_esc[w] = True
            if mode == 1:
                m6 = (
                    h[w][0] == h[w][6]
                    and h[w][1] == h[w][7]
                    and h[w][2] == h[w][8]
                    and h[w][3] == h[w][9]
                    and (((pe_hist[w] ^ (pe_hist[w] >> 6)) & 1) == 0)
                    and h[w][3] != MASK64
                )
                m8 = (
                    h[w][0] == h[w][8]
                    and h[w][1] == h[w][9]
                    and h[w][2] == h[w][10]
                    and h[w][3] == h[w][11]
                    and (((pe_hist[w] ^ (pe_hist[w] >> 8)) & 1) == 0)
                    and h[w][3] != MASK64
                )
                if m6 or m8:
                    lag68_cnt += 1
                    reset_w(w, esc_rng)
                    continue
            if in_trap[w] == 0:
                cur = (xr, h[w][1], h[w][2], h[w][3], pend_esc[w])
                found = False
                for tier, cap in ((b1[w], 64), (b2[w], 16384), (b3[w], None)):
                    tier[1] += 1
                    if not found and cur == tier[2]:
                        found = True
                    elif tier[1] == tier[0]:
                        tier[2] = cur
                        if cap is None or tier[0] < cap:
                            tier[0] <<= 1
                        tier[1] = 0
                if found:
                    in_trap[w] = 1
                    if mode == 2:
                        brent_cnt += 1
                        reset_w(w, esc_rng)
    return trace_xor, lag68_cnt, brent_cnt


def cluster_boot_ratio(num_by_c, den_by_c, rng, n_boot=5000):
    nc = len(num_by_c)
    pt = sum(num_by_c) / sum(den_by_c)
    boots = []
    rr = rng.randrange
    for _ in range(n_boot):
        s1 = s2 = 0.0
        for _ in range(nc):
            c = rr(nc)
            s1 += num_by_c[c]
            s2 += den_by_c[c]
        boots.append(s1 / s2)
    boots.sort()
    return round(pt, 5), [round(boots[int(0.025 * n_boot)], 5), round(boots[int(0.975 * n_boot)], 5)]


def cluster_boot_rate_ratio(rc_num, ac_num, rc_den, ac_den, rng, n_boot=5000):
    nc = len(rc_num)
    pt = (sum(rc_num) / sum(ac_num)) / (sum(rc_den) / sum(ac_den))
    boots = []
    rr = rng.randrange
    for _ in range(n_boot):
        rn = an = rd = ad = 0.0
        for _ in range(nc):
            c = rr(nc)
            rn += rc_num[c]
            an += ac_num[c]
            rd += rc_den[c]
            ad += ac_den[c]
        boots.append((rn / an) / (rd / ad))
    boots.sort()
    return round(pt, 4), [round(boots[int(0.025 * n_boot)], 4), round(boots[int(0.975 * n_boot)], 4)]


def main():
    t0 = time.perf_counter()
    freeze_bytes = FREEZE_PATH.read_bytes()
    data_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in freeze_bytes and b"\r" not in data_bytes
    freeze_sha = hashlib.sha256(freeze_bytes).hexdigest()
    data_sha = hashlib.sha256(data_bytes).hexdigest()

    freeze = json.loads(freeze_bytes.decode("utf-8"))
    curves = freeze["curves"]
    targets = freeze["targets"]
    assert len(curves) == 20 and len(targets) == 100

    # 1. Independently certify all 20 fresh 56-bit j=0 curves
    seen_p = set()
    for i, cv in enumerate(curves):
        p, b, r, px, py = cv["p"], cv["b"], cv["r"], cv["px"], cv["py"]
        assert cv["idx"] == i and p not in seen_p
        seen_p.add(p)
        c_off = (1 << 56) - p
        assert 35001 <= c_off < (1 << 16) and p % 3 == 1 and is_prime(p)
        assert is_prime(r) and abs(p + 1 - r) <= 2 * math.isqrt(p) + 1
        assert (py * py - px * px * px - b) % p == 0
        assert ec_mul(p, r, (px, py)) is None

    # 2. Verify all 100 public targets Q lie on their curves
    target_map = {}
    for t in targets:
        ci, ti = t["curve"], t["target"]
        cv = curves[ci]
        qx, qy = t["qx"], t["qy"]
        assert (qy * qy - qx * qx * qx - cv["b"]) % cv["p"] == 0
        target_map[(ci, ti)] = t
    assert len(target_map) == 100

    # 3. Parse all 400 solve rows and verify EVERY recovered scalar by [k_rec]P == Q
    tsv = lzma.decompress(base64.b64decode(data_bytes.strip())).decode("utf-8")
    rows = list(csv.DictReader(io.StringIO(tsv), delimiter="\t"))
    assert len(rows) == 400

    by_cell = {}
    k_verified = {}
    for row in rows:
        ci = int(row["curve"])
        ti = int(row["target"])
        j_val = int(row["J"])
        db = int(row["DB"])
        mode = int(row["mode"])
        seed = int(row["seed"])
        solved = int(row["solved"])
        k_rec = int(row["k_rec"])
        assert j_val == 256 and db in (18, 24) and mode in (1, 2) and solved == 1
        t = target_map[(ci, ti)]
        assert seed == t["seed"]
        cv = curves[ci]
        assert 1 <= k_rec < cv["r"]
        pt = ec_mul(cv["p"], k_rec, (cv["px"], cv["py"]))
        assert pt == (t["qx"], t["qy"]), f"[k]P != Q at {(ci, ti, db, mode)}"
        if (ci, ti) in k_verified:
            assert k_verified[(ci, ti)] == k_rec
        else:
            k_verified[(ci, ti)] = k_rec
        by_cell[(db, mode, ci, ti)] = row
    assert len(by_cell) == 400

    # 4. Replay all 4 x 8,192-step Python vs C traces (both arms, live lag-6/8 & Brent)
    traces_ok = 0
    for tc in freeze["trace_checks"]:
        ci, ti = tc["curve"], tc["target"]
        got_xor, got_l68, got_br = py_trace_walk(
            curves[ci], target_map[(ci, ti)], tc["J"], tc["DB"], tc["mode"], tc["steps"]
        )
        assert got_xor == tc["trace_xor"], f"Trace XOR mismatch on {tc}"
        assert got_l68 == tc["lag68_respawns"] and got_br == tc["brent_rescues"]
        traces_ok += 1
    assert traces_ok == 4

    # 5. Compute per-DB arm aggregates & 20-curve cluster bootstrap 95% CIs
    rng = random.Random(2365)
    summary = {}
    total_adds_all = 0
    for db in (18, 24):
        db_obj = {}
        for mode, name in ((1, "fullstate_lag68"), (2, "brent_3tier")):
            rs = [by_cell[(db, mode, ci, ti)] for ci in range(20) for ti in range(5)]
            adds = sum(int(r["adds"]) for r in rs)
            total_adds_all += adds
            l68 = sum(int(r["lag68_respawns"]) for r in rs)
            l6 = sum(int(r["lag6_respawns"]) for r in rs)
            l8 = sum(int(r["lag8_respawns"]) for r in rs)
            br = sum(int(r["brent_rescues"]) for r in rs)
            tot_resp = l68 + br
            ent = sum(int(r["entries"]) for r in rs)
            udp = sum(int(r["useless_dps"]) for r in rs)
            cap_r = sum(int(r["cap_restarts"]) for r in rs)
            dead_w = sum(int(r["dead_walkers_end"]) for r in rs)
            dead_a = sum(int(r["dead_adds_pure"]) + int(r["dead_adds_chase"]) for r in rs)
            uncaught_nondiv68 = sum(int(r["uncaught_nondiv68"]) for r in rs) if mode == 1 else 0
            brent_seen_div68 = sum(int(r["brent_seen_div68"]) for r in rs) if mode == 1 else 0
            p_hist = {
                k: sum(int(r[f"pure_{k}"]) + int(r[f"chase_{k}"]) for r in rs)
                for k in ("p2", "p3", "p4", "p5", "p6", "p7", "p8", "pgt8")
            }
            db_obj[name] = {
                "adds_B": round(adds / 1e9, 4),
                "respawns_total": tot_resp,
                "lag68_respawns": l68,
                "lag6_respawns": l6,
                "lag8_respawns": l8,
                "brent_rescues": br,
                "respawn_rate_e7": round(tot_resp / adds * 1e7, 4),
                "dp_entries": ent,
                "useless_dps": udp,
                "cap_restarts": cap_r,
                "dead_walkers_end": dead_w,
                "dead_walker_pct": round(100.0 * dead_w / 3200.0, 4),
                "dead_adds_pct": round(100.0 * dead_a / adds, 5),
                "uncaught_nondiv68": uncaught_nondiv68,
                "brent_seen_div68": brent_seen_div68,
                "period_hist": p_hist,
            }

        adds_c = {
            m: [sum(int(by_cell[(db, m, ci, ti)]["adds"]) for ti in range(5)) for ci in range(20)]
            for m in (1, 2)
        }
        resp_c = {
            m: [
                sum(
                    int(by_cell[(db, m, ci, ti)]["lag68_respawns"])
                    + int(by_cell[(db, m, ci, ti)]["brent_rescues"])
                    for ti in range(5)
                )
                for ci in range(20)
            ]
            for m in (1, 2)
        }

        w_rat, w_ci = cluster_boot_ratio(adds_c[1], adds_c[2], rng)
        rr_rat, rr_ci = cluster_boot_rate_ratio(resp_c[1], adds_c[1], resp_c[2], adds_c[2], rng)
        dead_c = [
            sum(
                int(by_cell[(db, 1, ci, ti)]["dead_adds_pure"])
                + int(by_cell[(db, 1, ci, ti)]["dead_adds_chase"])
                for ti in range(5)
            )
            for ci in range(20)
        ]
        da_pct_raw, da_ci_raw = cluster_boot_ratio([100.0 * x for x in dead_c], adds_c[1], rng)
        db_obj["ratios"] = {
            "work_fullstate_vs_brent": w_rat,
            "work_fullstate_vs_brent_ci95": w_ci,
            "respawn_rate_fullstate_vs_brent": rr_rat,
            "respawn_rate_fullstate_vs_brent_ci95": rr_ci,
            "dead_adds_pct_fullstate_ci95": da_ci_raw,
        }
        summary[f"DB{db}"] = db_obj

    r18 = summary["DB18"]["ratios"]
    r24 = summary["DB24"]["ratios"]
    m1_adds_pooled = sum(int(by_cell[(db, 1, ci, ti)]["adds"]) for db in (18, 24) for ci in range(20) for ti in range(5))
    m1_dead_pooled = sum(
        int(by_cell[(db, 1, ci, ti)]["dead_adds_pure"]) + int(by_cell[(db, 1, ci, ti)]["dead_adds_chase"])
        for db in (18, 24) for ci in range(20) for ti in range(5)
    )
    dead_adds_pct_pooled = round(100.0 * m1_dead_pooled / m1_adds_pooled, 5)
    short_dead_db24 = sum(
        int(by_cell[(24, 1, ci, ti)]["dead_adds_pure"]) + int(by_cell[(24, 1, ci, ti)]["dead_adds_chase"])
        for ci in range(20) for ti in range(5)
        if int(by_cell[(24, 1, ci, ti)]["max_period"]) <= 64
    )
    short_dead_pct_db24 = round(100.0 * short_dead_db24 / sum(int(by_cell[(24, 1, ci, ti)]["adds"]) for ci in range(20) for ti in range(5)), 5)

    checks = {
        "rate_in_0p95_1p00_db18": 0.95 <= r18["respawn_rate_fullstate_vs_brent"] <= 1.00,
        "rate_in_0p95_1p00_db24": 0.95 <= r24["respawn_rate_fullstate_vs_brent"] <= 1.00,
        "work_within_1pct_db18": abs(r18["work_fullstate_vs_brent"] - 1.0) <= 0.01,
        "work_within_1pct_db24": abs(r24["work_fullstate_vs_brent"] - 1.0) <= 0.01,
        "dead_adds_lt_0p1pct_db18": summary["DB18"]["fullstate_lag68"]["dead_adds_pct"] < 0.1,
        "dead_adds_lt_0p1pct_db24": summary["DB24"]["fullstate_lag68"]["dead_adds_pct"] < 0.1,
        "dead_adds_lt_0p1pct_pooled": dead_adds_pct_pooled < 0.1,
        "short_trap_dead_adds_pct_db24": short_dead_pct_db24,
        "dead_adds_pct_pooled": dead_adds_pct_pooled,
    }
    primary_ok = (
        checks["rate_in_0p95_1p00_db18"]
        and checks["rate_in_0p95_1p00_db24"]
        and checks["work_within_1pct_db18"]
        and checks["work_within_1pct_db24"]
    )
    verdict = "supports" if primary_ok else "refutes"

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2365",
        "freeze_sha256": freeze_sha,
        "data_sha256": data_sha,
        "curves_certified": 20,
        "targets_verified": 100,
        "solves_verified_kP_eq_Q": 400,
        "traces_verified_exact": traces_ok,
        "total_adds_B": round(total_adds_all / 1e9, 3),
        "DB18": summary["DB18"],
        "DB24": summary["DB24"],
        "checks": checks,
        "verdict": verdict,
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
