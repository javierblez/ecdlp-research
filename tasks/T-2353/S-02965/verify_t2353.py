#!/usr/bin/env python3
"""
Independent stdlib verifier for T-2353:
  1. Certifies all 20 56-bit j=0 pseudo-Mersenne curves and 100 fresh targets.
  2. Re-simulates 4,096 EC walk steps in pure Python for all 3 modes (0, 1, 2) and verifies
     bit-for-bit trace_xor equality with the Rust engine.
  3. Independently verifies [k_rec]P == Q for all 1,200 solved 56-bit ECDLP instances.
  4. Recomputes Part 1 J-scaling power-law exponents (J in {64,128,256,512}) and Part 2
     3-arm ablation ratios (DB in {10,18,24}) with 10,000 curve-cluster bootstrap 95% CIs.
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

WORK = Path(__file__).resolve().parent
FREEZE_PATH = WORK / "freeze_t2353.json"
DATA_PATH = WORK / "data_t2353.lzma.b64"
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
    p = curve["p"]
    r = curve["r"]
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

    wx = [0]*W; wy = [0]*W; wa = [0]*W; wb = [0]*W
    h = [[MASK64]*8 for _ in range(W)]
    pend_esc = [False]*W; since_dp = [0]*W
    dp_map = {}

    def reset_w(w, rng):
        x, y, a, b = spawn(rng)
        wx[w], wy[w], wa[w], wb[w] = x, y, a, b
        h[w] = [x] + [MASK64]*7
        pend_esc[w] = False
        since_dp[w] = 0

    for w in range(W):
        reset_w(w, start_rng)

    adds = 0
    trace_xor = 0
    while adds < trace_steps:
        nx = [0]*W; ny = [0]*W; na = [0]*W; nb = [0]*W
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
            hit24 = xr in (h[w][1], h[w][2], h[w][3])
            h[w] = [xr] + h[w][:7]
            if hit24:
                pend_esc[w] = True
    return trace_xor


def ols_slope(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def pct_ci(vals):
    s = sorted(vals)
    n = len(s)
    return s[int(0.025 * n)], s[int(0.975 * n)]


def main():
    t0 = time.time()
    freeze_raw = FREEZE_PATH.read_bytes()
    data_raw = DATA_PATH.read_bytes()
    assert b"\r" not in freeze_raw and b"\r" not in data_raw
    freeze_sha = hashlib.sha256(freeze_raw).hexdigest()
    data_sha = hashlib.sha256(data_raw).hexdigest()
    freeze = json.loads(freeze_raw.decode("utf-8"))

    # 1. Certify all 20 curves and 100 targets
    curves = {c["idx"]: c for c in freeze["curves"]}
    assert len(curves) == 20
    for c in curves.values():
        p, b, r, px, py = c["p"], c["b"], c["r"], c["px"], c["py"]
        assert is_prime(p) and p % 3 == 1 and (1 << 56) - p < (1 << 16)
        assert is_prime(r) and r * r > 16 * p
        assert (py * py - (px * px * px + b)) % p == 0
        assert ec_mul(p, r, (px, py)) is None

    targets = {}
    for tg in freeze["targets"]:
        c = curves[tg["curve"]]
        Q = ec_mul(c["p"], tg["n"], (c["px"], c["py"]))
        assert Q == (tg["qx"], tg["qy"])
        targets[(tg["curve"], tg["target"])] = tg
    assert len(targets) == 100

    # 2. Bit-for-bit Python trace cross-check for all 3 modes
    xcheck_steps = 0
    for tc in freeze["trace_cross_checks"]:
        tg = targets[(tc["curve"], tc["target"])]
        py_xor = py_trace_walk(curves[tc["curve"]], tg["n"], tc["J"], tc["DB"], tc["mode"], tc["seed"], tc["steps"])
        assert py_xor == tc["trace_xor"], f"Trace mismatch mode={tc['mode']}"
        xcheck_steps += tc["steps"]

    # 3. Unpack all 1,200 rows and verify EVERY recovered scalar [k_rec]P == Q
    tsv_text = lzma.decompress(base64.b64decode(data_raw)).decode("utf-8")
    rows = list(csv.DictReader(io.StringIO(tsv_text), delimiter="\t"))
    assert len(rows) == 1200, f"Expected 1200 rows, got {len(rows)}"

    # Cache verified (curve, target) scalar checks and also independently compute [k_rec]P == Q for every row
    total_adds = 0
    scalars_verified = 0
    by_cell = {}
    for row in rows:
        c_idx = int(row["curve"])
        t_idx = int(row["target"])
        J = int(row["J"])
        DB = int(row["DB"])
        mode = int(row["mode"])
        seed = int(row["seed"])
        k_rec = int(row["k_rec"])
        solved = int(row["solved"])
        adds = int(row["adds"])
        assert solved == 1
        tg = targets[(c_idx, t_idx)]
        assert seed == tg["seed"]
        c = curves[c_idx]
        # Independent [k_rec]P == Q verification
        assert ec_mul(c["p"], k_rec, (c["px"], c["py"])) == (tg["qx"], tg["qy"])
        scalars_verified += 1
        total_adds += adds
        by_cell.setdefault((J, DB, mode), []).append(row)

    assert scalars_verified == 1200
    assert len(by_cell) == 12

    # 4. Part 1: Passive J-scaling across J in {64, 128, 256, 512} at DB=10, mode=0
    Js = [64, 128, 256, 512]
    log_Js = [math.log(J) for J in Js]
    # Per-curve aggregates for cluster bootstrap (20 curves)
    p1_curve = {J: {c: [0, 0, 0, 0, 0, 0] for c in range(20)} for J in Js}
    # fields: [live_adds, tot_traps, pure_58, chase_all, traps_le8, traps_gt8]
    p1_summary = {}
    for J in Js:
        crows = by_cell[(J, 10, 0)]
        assert len(crows) == 100
        per_totals = {f"pure_p{k}": 0 for k in ("2", "3", "4", "5", "6", "7", "8", "gt8")}
        per_totals.update({f"chase_p{k}": 0 for k in ("2", "3", "4", "5", "6", "7", "8", "gt8")})
        sum_adds = 0
        sum_live = 0
        for r in crows:
            c_idx = int(r["curve"])
            a = int(r["adds"])
            dp = int(r["dead_adds_pure"])
            dc = int(r["dead_adds_chase"])
            live = a - dp - dc
            sum_adds += a
            sum_live += live
            p_all = 0
            p_58 = 0
            c_all = 0
            le8 = 0
            gt8 = 0
            for k in ("2", "3", "4", "5", "6", "7", "8", "gt8"):
                pv = int(r[f"pure_p{k}"])
                cv = int(r[f"chase_p{k}"])
                per_totals[f"pure_p{k}"] += pv
                per_totals[f"chase_p{k}"] += cv
                p_all += pv
                c_all += cv
                if k in ("5", "6", "7", "8"):
                    p_58 += pv
                if k == "gt8":
                    gt8 += pv + cv
                else:
                    le8 += pv + cv
            st = p1_curve[J][c_idx]
            st[0] += live
            st[1] += p_all + c_all
            st[2] += p_58
            st[3] += c_all
            st[4] += le8
            st[5] += gt8
        tot_t = sum(p1_curve[J][c][1] for c in range(20))
        pure_58 = sum(p1_curve[J][c][2] for c in range(20))
        chase_t = sum(p1_curve[J][c][3] for c in range(20))
        le8_t = sum(p1_curve[J][c][4] for c in range(20))
        p1_summary[str(J)] = {
            "live_adds": sum_live,
            "tot_traps": tot_t,
            "pure_p6": per_totals["pure_p6"],
            "pure_58": pure_58,
            "chase_p2": per_totals["chase_p2"],
            "chase_all": chase_t,
            "le8_frac": round(le8_t / tot_t, 6) if tot_t else 0.0,
            "rate_tot": float(f"{tot_t / sum_live:.6e}"),
            "rate_pure58": float(f"{pure_58 / sum_live:.6e}"),
            "rate_chase": float(f"{chase_t / sum_live:.6e}"),
        }

    # Fit power-law exponents with 10,000 curve-cluster bootstrap resamples
    def fit_alpha(idx_col, curve_sample):
        rates = []
        for J in Js:
            num = sum(p1_curve[J][c][idx_col] for c in curve_sample)
            den = sum(p1_curve[J][c][0] for c in curve_sample)
            if num <= 0:
                return None
            rates.append(math.log(num / den))
        return -ols_slope(log_Js, rates)

    all20 = list(range(20))
    alpha_tot_pt = fit_alpha(1, all20)
    alpha_pure_pt = fit_alpha(2, all20)
    alpha_chase_pt = fit_alpha(3, all20)

    rng = random.Random(2353001)
    B = 10000
    boot_samples = [[rng.randrange(20) for _ in range(20)] for _ in range(B)]
    bt_tot = [v for s in boot_samples if (v := fit_alpha(1, s)) is not None]
    bt_pure = [v for s in boot_samples if (v := fit_alpha(2, s)) is not None]
    bt_chase = [v for s in boot_samples if (v := fit_alpha(3, s)) is not None]
    ci_tot = pct_ci(bt_tot)
    ci_pure = pct_ci(bt_pure)
    ci_chase = pct_ci(bt_chase)

    # 5. Part 2: 3-Arm Comparison at J=256, DB in {10, 18, 24}
    p2_summary = {}
    pooled_curve_m0 = [0] * 20
    pooled_curve_m1 = [0] * 20
    pooled_curve_m2 = [0] * 20
    for DB in (10, 18, 24):
        c_adds = {m: [0] * 20 for m in (0, 1, 2)}
        mode_stats = {}
        for m in (0, 1, 2):
            crows = by_cell[(256, DB, m)]
            assert len(crows) == 100
            s_adds = 0
            s_dead = 0
            s_l58 = 0
            s_udp = 0
            s_brent = 0
            s_cap = 0
            s_leaked_traps = 0
            for r in crows:
                ci = int(r["curve"])
                a = int(r["adds"])
                c_adds[m][ci] += a
                s_adds += a
                s_dead += int(r["dead_adds_pure"]) + int(r["dead_adds_chase"])
                s_l58 += int(r["lag58_respawns"])
                s_udp += int(r["useless_dp_respawns"])
                s_brent += int(r["brent_rescues"])
                s_cap += int(r["cap_restarts"])
                for k in ("2", "3", "4", "5", "6", "7", "8", "gt8"):
                    s_leaked_traps += int(r[f"pure_p{k}"]) + int(r[f"chase_p{k}"])
            mode_stats[str(m)] = {
                "mean_adds_M": round(s_adds / (100 * 1e6), 3),
                "dead_pct": round(100.0 * s_dead / s_adds, 5),
                "lag58_resp": s_l58,
                "udp_resp": s_udp,
                "brent_resc": s_brent,
                "cap_rest": s_cap,
                "traps_obs": s_leaked_traps,
            }
        for ci in range(20):
            pooled_curve_m0[ci] += c_adds[0][ci]
            pooled_curve_m1[ci] += c_adds[1][ci]
            pooled_curve_m2[ci] += c_adds[2][ci]

        r02_pt = sum(c_adds[0]) / sum(c_adds[2])
        r12_pt = sum(c_adds[1]) / sum(c_adds[2])
        bt_r02 = [sum(c_adds[0][c] for c in s) / sum(c_adds[2][c] for c in s) for s in boot_samples]
        bt_r12 = [sum(c_adds[1][c] for c in s) / sum(c_adds[2][c] for c in s) for s in boot_samples]
        p2_summary[f"DB{DB}"] = {
            "m0_base": mode_stats["0"],
            "m1_lag58": mode_stats["1"],
            "m2_brent": mode_stats["2"],
            "base_over_brent_ci": [round(r02_pt, 5), round(pct_ci(bt_r02)[0], 5), round(pct_ci(bt_r02)[1], 5)],
            "lag58_over_brent_ci": [round(r12_pt, 5), round(pct_ci(bt_r12)[0], 5), round(pct_ci(bt_r12)[1], 5)],
        }

    p_r02 = sum(pooled_curve_m0) / sum(pooled_curve_m2)
    p_r12 = sum(pooled_curve_m1) / sum(pooled_curve_m2)
    bt_p02 = [sum(pooled_curve_m0[c] for c in s) / sum(pooled_curve_m2[c] for c in s) for s in boot_samples]
    bt_p12 = [sum(pooled_curve_m1[c] for c in s) / sum(pooled_curve_m2[c] for c in s) for s in boot_samples]

    out = {
        "task": "T-2353",
        "freeze_sha256": freeze_sha,
        "data_sha256": data_sha,
        "curves_certified": 20,
        "targets_verified": 100,
        "xcheck_steps_exact": xcheck_steps,
        "rows": len(rows),
        "scalars_verified": scalars_verified,
        "total_additions": total_adds,
        "part1_J_rates": {J: p1_summary[J]["rate_tot"] for J in ("64", "128", "256", "512")},
        "part1_J_counts": {J: [p1_summary[J]["tot_traps"], p1_summary[J]["pure_p6"], p1_summary[J]["chase_p2"]] for J in ("64", "128", "256", "512")},
        "alpha_tot_ci": [round(alpha_tot_pt, 4), round(ci_tot[0], 4), round(ci_tot[1], 4)],
        "alpha_pure58_ci": [round(alpha_pure_pt, 4), round(ci_pure[0], 4), round(ci_pure[1], 4)],
        "alpha_chase_ci": [round(alpha_chase_pt, 4), round(ci_chase[0], 4), round(ci_chase[1], 4)],
        "part2_DB10": {
            "base_over_brent": p2_summary["DB10"]["base_over_brent_ci"],
            "lag58_over_brent": p2_summary["DB10"]["lag58_over_brent_ci"],
            "dead_pct_m0_m1": [p2_summary["DB10"]["m0_base"]["dead_pct"], p2_summary["DB10"]["m1_lag58"]["dead_pct"]],
            "m1_leaked_traps": p2_summary["DB10"]["m1_lag58"]["traps_obs"],
        },
        "part2_DB18": {
            "base_over_brent": p2_summary["DB18"]["base_over_brent_ci"],
            "lag58_over_brent": p2_summary["DB18"]["lag58_over_brent_ci"],
            "dead_pct_m0_m1": [p2_summary["DB18"]["m0_base"]["dead_pct"], p2_summary["DB18"]["m1_lag58"]["dead_pct"]],
            "m1_leaked_traps": p2_summary["DB18"]["m1_lag58"]["traps_obs"],
        },
        "part2_DB24": {
            "base_over_brent": p2_summary["DB24"]["base_over_brent_ci"],
            "lag58_over_brent": p2_summary["DB24"]["lag58_over_brent_ci"],
            "dead_pct_m0_m1": [p2_summary["DB24"]["m0_base"]["dead_pct"], p2_summary["DB24"]["m1_lag58"]["dead_pct"]],
            "m1_leaked_traps": p2_summary["DB24"]["m1_lag58"]["traps_obs"],
        },
        "part2_pooled_base_over_brent": [round(p_r02, 5), round(pct_ci(bt_p02)[0], 5), round(pct_ci(bt_p02)[1], 5)],
        "part2_pooled_lag58_over_brent": [round(p_r12, 5), round(pct_ci(bt_p12)[0], 5), round(pct_ci(bt_p12)[1], 5)],
        "elapsed_s": round(time.time() - t0, 3),
        "ok": True,
    }
    text = json.dumps(out, indent=2)
    assert len(text.encode("utf-8")) < 6000, f"JSON too big: {len(text.encode('utf-8'))} B"
    print(text)


if __name__ == "__main__":
    main()
