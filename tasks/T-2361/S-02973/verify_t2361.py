#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2361:
Does 2-step confirmed lag 5..8 respawn eliminate the DB=24 false-positive penalty
and match Brent within 1%?
Independently verifies all 20 certified 56-bit j=0 curves, 100 public targets Q,
600/600 recovered scalars by [k]P == Q, 3x4,096-step Python vs Rust traces across
modes 1/2/3, and all paired work / respawn-rate ratios with curve-cluster bootstrap CIs.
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
FREEZE_PATH = HERE / "freeze_t2361.json"
DATA_PATH = HERE / "data_t2361.lzma.b64"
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


def py_trace_walk(curve: dict, target_n: int, j_size: int, db: int, mode: int, seed: int, trace_steps: int) -> int:
    W = 32
    p, r = curve["p"], curve["r"]
    P = (curve["px"], curve["py"])
    Q = ec_mul(p, target_n, P)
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
                jx.append(pt[0]); jy.append(pt[1]); ja.append(a); jb.append(b)
                break

    def fold(y, a, b):
        if y & 1:
            return (0 if y == 0 else p - y, 0 if a == 0 else r - a, 0 if b == 0 else r - b)
        return (y, a, b)

    def spawn(rng):
        while True:
            a = 1 + rng.next_mod(r - 1)
            b = 1 + rng.next_mod(r - 1)
            pt = ec_add(p, ec_mul(p, a, P), ec_mul(p, b, Q))
            if pt is not None:
                yf, af, bf = fold(pt[1], a, b)
                return pt[0], yf, af, bf

    wx = [0] * W; wy = [0] * W; wa = [0] * W; wb = [0] * W
    h = [[MASK64] * 9 for _ in range(W)]
    pend_esc = [False] * W; since_dp = [0] * W
    dp_map = {}

    def reset_w(w, rng):
        x, y, a, b = spawn(rng)
        wx[w], wy[w], wa[w], wb[w] = x, y, a, b
        h[w] = [x] + [MASK64] * 8
        pend_esc[w] = False
        since_dp[w] = 0

    for w in range(W):
        reset_w(w, start_rng)

    adds = 0
    trace_xor = 0
    while adds < trace_steps:
        nx = [0] * W; ny = [0] * W; na = [0] * W; nb = [0] * W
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
                b3 = (wb[w] + jb[k]) % r
                yf, af, bf = fold(pt[1], a3, b3)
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
                if xr in dp_map:
                    a0, b0 = dp_map[xr]
                    if b0 == wb[w] and mode == 1:
                        reset_w(w, esc_rng)
                        continue
                else:
                    dp_map[xr] = (wa[w], wb[w])
            if since_dp[w] >= cap_limit:
                reset_w(w, esc_rng)
                continue
            if mode == 1 and (xr in (h[w][4], h[w][5], h[w][6], h[w][7])):
                reset_w(w, esc_rng)
                continue
            if mode == 3 and (
                (xr == h[w][4] and h[w][0] == h[w][5])
                or (xr == h[w][5] and h[w][0] == h[w][6])
                or (xr == h[w][6] and h[w][0] == h[w][7])
                or (xr == h[w][7] and h[w][0] == h[w][8])
            ):
                reset_w(w, esc_rng)
                continue
            hit24 = xr in (h[w][1], h[w][2], h[w][3])
            h[w] = [xr] + h[w][:8]
            if hit24:
                pend_esc[w] = True
    return trace_xor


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
            rn += rc_num[c]; an += ac_num[c]
            rd += rc_den[c]; ad += ac_den[c]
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

    # 1. Independently certify all 20 56-bit j=0 curves
    seen_p = set()
    for i, cv in enumerate(curves):
        p, b, r, px, py = cv["p"], cv["b"], cv["r"], cv["px"], cv["py"]
        assert cv["idx"] == i and p not in seen_p
        seen_p.add(p)
        c_off = (1 << 56) - p
        assert 20001 <= c_off < (1 << 16) and p % 3 == 1 and is_prime(p)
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

    # 3. Parse all 600 solve rows and verify EVERY recovered scalar by [k_rec]P == Q
    tsv = lzma.decompress(base64.b64decode(data_bytes.strip())).decode("utf-8")
    rows = list(csv.DictReader(io.StringIO(tsv), delimiter="\t"))
    assert len(rows) == 600

    by_cell = {}
    k_verified_map = {}
    for row in rows:
        ci = int(row["curve"]); ti = int(row["target"])
        j_val = int(row["J"]); db = int(row["DB"]); mode = int(row["mode"])
        seed = int(row["seed"]); solved = int(row["solved"]); k_rec = int(row["k_rec"])
        assert j_val == 256 and db in (18, 24) and mode in (1, 2, 3) and solved == 1
        t = target_map[(ci, ti)]
        assert seed == t["seed"]
        cv = curves[ci]
        assert 1 <= k_rec < cv["r"]
        # Independent elliptic-curve scalar multiplication check [k_rec]P == Q
        pt = ec_mul(cv["p"], k_rec, (cv["px"], cv["py"]))
        assert pt == (t["qx"], t["qy"]), f"[k]P != Q at {(ci, ti, db, mode)}"
        if (ci, ti) in k_verified_map:
            assert k_verified_map[(ci, ti)] == k_rec
        else:
            k_verified_map[(ci, ti)] = k_rec
        by_cell[(db, mode, ci, ti)] = row
    assert len(by_cell) == 600

    # 4. Replay all 3 x 4,096-step Python vs Rust trace cross-checks (modes 1, 2, 3)
    traces_ok = 0
    for tc in freeze["trace_checks"]:
        ci, ti = tc["curve"], tc["target"]
        k_true = k_verified_map[(ci, ti)]
        got_xor = py_trace_walk(curves[ci], k_true, tc["J"], tc["DB"], tc["mode"], tc["seed"], tc["steps"])
        assert got_xor == tc["trace_xor"], f"Trace mismatch {tc}: got {got_xor}"
        traces_ok += 1
    assert traces_ok == 3

    # 5. Compute per-DB aggregates and curve-cluster bootstrap 95% CIs
    rng = random.Random(2361)
    summary = {}
    total_adds_all = 0
    for db in (18, 24):
        db_obj = {}
        for mode, name in ((1, "single_lag58"), (3, "twostep_lag58"), (2, "brent_3tier")):
            rs = [by_cell[(db, mode, ci, ti)] for ci in range(20) for ti in range(5)]
            adds = sum(int(r["adds"]) for r in rs)
            total_adds_all += adds
            l58 = sum(int(r["lag58_respawns"]) for r in rs)
            udpr = sum(int(r["useless_dp_respawns"]) for r in rs)
            udp = sum(int(r["useless_dps"]) for r in rs)
            br = sum(int(r["brent_rescues"]) for r in rs)
            tot_resp = l58 + udpr + br
            ent = sum(int(r["entries"]) for r in rs)
            dead_w = sum(int(r["dead_walkers_end"]) for r in rs)
            dead_a = sum(int(r["dead_adds_pure"]) + int(r["dead_adds_chase"]) for r in rs)
            uncaught = sum(
                int(r[f"pure_{k}"]) + int(r[f"chase_{k}"])
                for r in rs
                for k in ("p2", "p3", "p4", "p5", "p6", "p7", "p8", "pgt8")
            ) if mode != 2 else 0
            db_obj[name] = {
                "adds_B": round(adds / 1e9, 4),
                "respawns_total": tot_resp,
                "lag58_respawns": l58,
                "useless_dp_respawns": udpr,
                "useless_dps": udp,
                "brent_rescues": br,
                "respawn_rate_e7": round(tot_resp / adds * 1e7, 4),
                "dp_entries": ent,
                "dead_walkers_end": dead_w,
                "dead_walker_pct": round(100.0 * dead_w / 3200.0, 4),
                "dead_adds_pct": round(100.0 * dead_a / adds, 5),
                "uncaught_traps": uncaught,
            }

        # Curve-cluster bootstrap for paired work ratios and respawn-rate ratios
        adds_c = {
            m: [sum(int(by_cell[(db, m, ci, ti)]["adds"]) for ti in range(5)) for ci in range(20)]
            for m in (1, 2, 3)
        }
        resp_c = {
            m: [
                sum(
                    int(by_cell[(db, m, ci, ti)]["lag58_respawns"])
                    + int(by_cell[(db, m, ci, ti)]["useless_dp_respawns"])
                    + int(by_cell[(db, m, ci, ti)]["brent_rescues"])
                    for ti in range(5)
                )
                for ci in range(20)
            ]
            for m in (1, 2, 3)
        }

        w_s_b, w_s_b_ci = cluster_boot_ratio(adds_c[1], adds_c[2], rng)
        w_2_b, w_2_b_ci = cluster_boot_ratio(adds_c[3], adds_c[2], rng)
        w_2_s, w_2_s_ci = cluster_boot_ratio(adds_c[3], adds_c[1], rng)

        rate_b = sum(resp_c[2]) / sum(adds_c[2])
        rr_s_b, rr_s_b_ci = cluster_boot_rate_ratio(resp_c[1], adds_c[1], resp_c[2], adds_c[2], rng)
        rr_2_b, rr_2_b_ci = cluster_boot_rate_ratio(resp_c[3], adds_c[3], resp_c[2], adds_c[2], rng)
        rr_s_l58_b = round((db_obj["single_lag58"]["lag58_respawns"] / sum(adds_c[1])) / rate_b, 4)

        db_obj["ratios"] = {
            "work_single_vs_brent": w_s_b,
            "work_single_vs_brent_ci95": w_s_b_ci,
            "work_twostep_vs_brent": w_2_b,
            "work_twostep_vs_brent_ci95": w_2_b_ci,
            "work_twostep_vs_single": w_2_s,
            "work_twostep_vs_single_ci95": w_2_s_ci,
            "respawn_rate_single_vs_brent": rr_s_b,
            "respawn_rate_single_vs_brent_ci95": rr_s_b_ci,
            "respawn_rate_single_l58only_vs_brent": rr_s_l58_b,
            "respawn_rate_twostep_vs_brent": rr_2_b,
            "respawn_rate_twostep_vs_brent_ci95": rr_2_b_ci,
        }
        summary[f"DB{db}"] = db_obj

    # Refutation check: 2-step lag58 respawn rate is ~1.96-1.99x Brent (>> 1.05x) and DB24 work is 1.068x Brent (>> 1.01x)
    assert summary["DB18"]["ratios"]["respawn_rate_twostep_vs_brent"] > 1.05
    assert summary["DB24"]["ratios"]["respawn_rate_twostep_vs_brent"] > 1.05
    assert summary["DB24"]["ratios"]["work_twostep_vs_brent"] > 1.01

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2361",
        "freeze_sha256": freeze_sha,
        "data_sha256": data_sha,
        "curves_certified": 20,
        "targets_verified": 100,
        "solves_verified_kP_eq_Q": 600,
        "traces_verified_exact": traces_ok,
        "total_adds_B": round(total_adds_all / 1e9, 3),
        "DB18": summary["DB18"],
        "DB24": summary["DB24"],
        "verdict": "refutes",
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
