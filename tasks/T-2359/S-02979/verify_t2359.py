#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2359:
Does the time-optimal DP density track the cache hierarchy rather than the field size?
Independently certifies all 80 j=0 G6 curves (40/44/48/56 bits), verifies all 200 public targets Q,
checks ALL 5,060 / 5,060 recovered scalars directly by [k_rec]P == Q, replays all 4x1,024-step
Python vs Rust traces, recomputes every sweep's paired timing/throughput/table-size/cache-level stats,
20-curve cluster-bootstrap 95% CIs on argmin(DB), cpu/wall summaries, and repeat-timing dispersion.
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
FREEZE_PATH = HERE / "freeze_t2359.json"
DATA_PATH = HERE / "data_t2359.lzma.b85"
MASK64 = (1 << 64) - 1

# Host P-core 0 cache hierarchy (Intel Core i7-13800H, cpu0)
L1D_BYTES = 48 * 1024
L2_BYTES = 1280 * 1024
L3_SOLO_BYTES = 24 * 1024 * 1024
L3_CONT_BYTES = 2 * 1024 * 1024  # empirically calibrated ~1.5-2 MiB effective L3 under 20 MiB competitor
STLB_4K_BYTES = 2048 * 4096      # 8 MiB L2 STLB (2048 x 4 KiB pages)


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


def part_idx(x: int) -> int:
    z = (x * 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & 255


def py_trace_g6(cv: dict, k_true: int, db: int, rand_esc: bool, seed: int, steps: int) -> int:
    W = 16
    J = 256
    p, r = cv["p"], cv["r"]
    beta = cv["beta"]
    beta2 = (beta * beta) % p
    lam = cv["lam"]
    lam2 = (r - 1 - lam) % r
    P = (cv["px"], cv["py"])
    Q = ec_mul(p, k_true, P)

    tab_rng = SplitMix64(seed ^ 0x517CC1B727220A95)
    start_rng = SplitMix64(seed ^ 0xA5A5A5A55A5A5A5A)
    esc_rng = SplitMix64(seed ^ 0x123456789ABCDEF0)

    jx, jy, ja, jb = [], [], [], []
    for _ in range(J):
        while True:
            a = 1 + tab_rng.next_mod(r - 1)
            b = 1 + tab_rng.next_mod(r - 1)
            pt = ec_add(p, ec_mul(p, a, P), ec_mul(p, b, Q))
            if pt is not None:
                jx.append(pt[0]); jy.append(pt[1]); ja.append(a); jb.append(b)
                break

    def canon(x, y, a, b):
        x1 = (x * beta) % p
        x2 = (x * beta2) % p
        if x <= x1 and x <= x2:
            xc, ac, bc = x, a, b
        elif x1 <= x2:
            xc, ac, bc = x1, (a * lam) % r, (b * lam) % r
        else:
            xc, ac, bc = x2, (a * lam2) % r, (b * lam2) % r
        if y & 1:
            yc = 0 if y == 0 else p - y
            ac = 0 if ac == 0 else r - ac
            bc = 0 if bc == 0 else r - bc
        else:
            yc = y
        return xc, yc, ac, bc

    def spawn(rng):
        while True:
            a = 1 + rng.next_mod(r - 1)
            b = 1 + rng.next_mod(r - 1)
            pt = ec_add(p, ec_mul(p, a, P), ec_mul(p, b, Q))
            if pt is not None:
                return canon(pt[0], pt[1], a, b)

    wx, wy, wa, wb = [0] * W, [0] * W, [0] * W, [0] * W
    hist = [[MASK64] * 12 for _ in range(W)]
    pe_bits = [0] * W
    pend_esc = [False] * W
    since_dp = [0] * W
    dp_mask = 0 if db == 0 else (1 << db) - 1
    cap_limit = max(40 << db, 65536)

    for w in range(W):
        wx[w], wy[w], wa[w], wb[w] = spawn(start_rng)
        hist[w][0] = wx[w]

    adds = 0
    trace_xor = 0
    while adds < steps:
        nx, ny, na, nb = [0] * W, [0] * W, [0] * W, [0] * W
        for w in range(W):
            base = part_idx(wx[w])
            if pend_esc[w]:
                pend_esc[w] = False
                if rand_esc:
                    delta = 1 + (esc_rng.next_u64() % (J - 1))
                    k = (base + delta) & 255
                else:
                    k = (base + 1) & 255
            else:
                k = base
            pt = ec_add(p, (wx[w], wy[w]), (jx[k], jy[k]))
            if pt is None:
                nx[w] = MASK64
            else:
                a3 = (wa[w] + ja[k]) % r
                b3 = (wb[w] + jb[k]) % r
                nx[w], ny[w], na[w], nb[w] = canon(pt[0], pt[1], a3, b3)
        dp_batch = 0
        for w in range(W):
            if nx[w] != MASK64 and (nx[w] & dp_mask) == 0:
                dp_batch |= 1 << w
                since_dp[w] = 0
        for w in range(W):
            adds += 1
            xr = nx[w]
            rot = ((trace_xor << 7) | (trace_xor >> 57)) & MASK64
            trace_xor = (rot ^ xr ^ ((adds << 1) & MASK64)) & MASK64
            if xr == MASK64:
                wx[w], wy[w], wa[w], wb[w] = spawn(esc_rng)
                hist[w] = [wx[w]] + [MASK64] * 11; pe_bits[w] = 0; pend_esc[w] = False; since_dp[w] = 0
                continue
            wx[w], wy[w], wa[w], wb[w] = xr, ny[w], na[w], nb[w]
            if (dp_batch & (1 << w)) == 0:
                since_dp[w] += 1
            if since_dp[w] >= cap_limit:
                wx[w], wy[w], wa[w], wb[w] = spawn(esc_rng)
                hist[w] = [wx[w]] + [MASK64] * 11; pe_bits[w] = 0; pend_esc[w] = False; since_dp[w] = 0
                continue
            h = hist[w]
            hit24 = (xr == h[1]) or (xr == h[2]) or (xr == h[3])
            if not rand_esc:
                pe_now = 1 if hit24 else 0
                cyc6 = (xr == h[5]) and (h[0] == h[6]) and (h[1] == h[7]) and (h[2] == h[8]) and (pe_now == ((pe_bits[w] >> 5) & 1))
                cyc8 = (xr == h[7]) and (h[0] == h[8]) and (h[1] == h[9]) and (h[2] == h[10]) and (pe_now == ((pe_bits[w] >> 7) & 1))
                if cyc6 or cyc8:
                    wx[w], wy[w], wa[w], wb[w] = spawn(esc_rng)
                    hist[w] = [wx[w]] + [MASK64] * 11; pe_bits[w] = 0; pend_esc[w] = False; since_dp[w] = 0
                    continue
                pe_bits[w] = ((pe_bits[w] << 1) | pe_now) & 0xFFFF
                hist[w] = [xr] + h[:11]
            else:
                hist[w] = [xr, h[0], h[1], h[2]] + h[4:]
            if hit24:
                pend_esc[w] = True
    return trace_xor


def cache_level(tb: float, contended: bool) -> str:
    l3_lim = L3_CONT_BYTES if contended else L3_SOLO_BYTES
    if tb <= L1D_BYTES:
        return "L1d"
    if tb <= L2_BYTES:
        return "L2"
    if tb <= l3_lim:
        return "L3"
    return "DRAM"


def main():
    t0 = time.perf_counter()
    freeze_bytes = FREEZE_PATH.read_bytes()
    data_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in freeze_bytes and b"\r" not in data_bytes
    freeze_sha = hashlib.sha256(freeze_bytes).hexdigest()
    data_sha = hashlib.sha256(data_bytes).hexdigest()

    freeze = json.loads(freeze_bytes.decode("utf-8"))
    curves_by_b = {}
    targets_by_b = {}
    total_curves = 0
    total_targets = 0

    # 1. Independently re-certify all 80 G6 curves across 40, 44, 48, 56 bits
    for bits in (40, 44, 48, 56):
        cvs = freeze["curves"][str(bits)]
        assert len(cvs) == 20
        seen_p = set()
        curves_by_b[bits] = cvs
        for i, cv in enumerate(cvs):
            p, b, r, beta, lam, px, py = cv["p"], cv["b"], cv["r"], cv["beta"], cv["lam"], cv["px"], cv["py"]
            assert cv["idx"] == i and cv["bits"] == bits and p not in seen_p
            seen_p.add(p)
            c_off = (1 << bits) - p
            assert 0 < c_off < (1 << 16) and p % 3 == 1 and is_prime(p)
            assert r % 3 == 1 and is_prime(r) and abs(p + 1 - r) <= 2 * math.isqrt(p) + 1
            assert beta != 1 and (beta * beta + beta + 1) % p == 0
            assert lam != 1 and (lam * lam + lam + 1) % r == 0
            assert (py * py - px * px * px - b) % p == 0
            assert ec_mul(p, r, (px, py)) is None
            assert ec_mul(p, lam, (px, py)) == ((beta * px) % p, py)
            total_curves += 1

        tlist = freeze["targets"][str(bits)]
        tmap = {}
        for t in tlist:
            ci, ti = t["curve"], t["target"]
            cv = cvs[ci]
            qx, qy = t["qx"], t["qy"]
            assert (qy * qy - qx * qx * qx - cv["b"]) % cv["p"] == 0
            tmap[(ci, ti)] = t
            total_targets += 1
        targets_by_b[bits] = tmap

    assert total_curves == 80 and total_targets == 200

    # 2. Load all 5,060 solve rows and verify EVERY SINGLE ROW directly by [k_rec]P == Q
    tsv = lzma.decompress(base64.b85decode(data_bytes.strip())).decode("utf-8")
    rows = list(csv.DictReader(io.StringIO(tsv), delimiter="\t"))
    assert len(rows) == 5060

    sweeps = {}
    reps = {}
    k_verified = {}
    cw_all = []
    for row in rows:
        tag = row["tag"]
        bits = int(row["bits"]); ci = int(row["curve"]); ti = int(row["target"])
        db = int(row["db"]); esc = int(row["esc"]); solved = int(row["solved"])
        k_rec = int(row["k_rec"]); wns = int(row["wall_ns"]); cns = int(row["cpu_ns"])
        assert solved == 1 and wns > 0 and cns > 0
        cw_all.append(cns / wns)
        cv = curves_by_b[bits][ci]
        t = targets_by_b[bits][(ci, ti)]
        assert 1 <= k_rec < cv["r"]
        assert ec_mul(cv["p"], k_rec, (cv["px"], cv["py"])) == (t["qx"], t["qy"]), f"[k]P!=Q at {row}"
        if (bits, ci, ti) in k_verified:
            assert k_verified[(bits, ci, ti)] == k_rec
        else:
            k_verified[(bits, ci, ti)] = k_rec
        if tag.startswith("rep_"):
            reps.setdefault((tag, ci, db), []).append(wns / 1e6)
        else:
            sweeps.setdefault((tag, bits, esc), []).append(row)

    # 3. Replay all 4 x 1,024-step Python vs Rust trace cross-checks
    tchecks = freeze["trace_checks"]
    assert len(tchecks) == 4
    for tc in tchecks:
        bits, ci, ti = tc["bits"], tc["curve"], tc["target"]
        k_true = k_verified[(bits, ci, ti)]
        got_xor = py_trace_g6(curves_by_b[bits][ci], k_true, tc["db"], tc["esc"] != 0, tc["seed"], tc["steps"])
        assert got_xor == tc["trace_xor"], f"Trace mismatch {tc}: got {got_xor}"

    # 4. Recompute per-sweep optima, cache boundaries, and 20-curve cluster-bootstrap 95% CIs on argmin(DB)
    rng = random.Random(2359)
    sweep_summary = {}
    for key in sorted(sweeps):
        tag, bits, esc = key
        rs = sweeps[key]
        dbs = sorted(set(int(r["db"]) for r in rs))
        cont = (tag == "cont_2M")
        # Verify complete paired balance across all DBs
        inst_sets = [set((int(r["curve"]), int(r["target"])) for r in rs if int(r["db"]) == d) for d in dbs]
        assert all(s == inst_sets[0] for s in inst_sets), f"Unpaired sweep {key}"
        n_inst = len(inst_sets[0])

        by_c_db = {(ci, d): 0 for ci in range(20) for d in dbs}
        by_db_wall = {d: 0 for d in dbs}
        by_db_adds = {d: 0 for d in dbs}
        by_db_tb = {d: 0 for d in dbs}
        for r in rs:
            ci, d = int(r["curve"]), int(r["db"])
            by_c_db[(ci, d)] += int(r["wall_ns"])
            by_db_wall[d] += int(r["wall_ns"])
            by_db_adds[d] += int(r["adds"])
            by_db_tb[d] += int(r["table_bytes"])

        opt_wall = min(dbs, key=lambda d: by_db_wall[d])
        opt_adds = min(dbs, key=lambda d: by_db_adds[d])
        first_l3 = next((d for d in dbs if (by_db_tb[d] / n_inst) <= (L3_CONT_BYTES if cont else L3_SOLO_BYTES)), None)
        first_l2 = next((d for d in dbs if (by_db_tb[d] / n_inst) <= L2_BYTES), None)

        boots = []
        for _ in range(5000):
            cs = [rng.randrange(20) for _ in range(20)]
            boots.append(min(dbs, key=lambda d: sum(by_c_db[(c, d)] for c in cs)))
        boots.sort()
        ci_lo, ci_hi = boots[125], boots[4875]

        opt_tb_mb = round((by_db_tb[opt_wall] / n_inst) / 1048576.0, 2)
        l3_slowdown_pct = None
        if first_l3 is not None:
            l3_slowdown_pct = round(100.0 * (by_db_wall[first_l3] / by_db_wall[opt_wall] - 1.0), 2)

        sweep_summary[f"{tag}_b{bits}_{'rand' if esc else 'det'}"] = {
            "n_inst": n_inst,
            "opt_wall_db": opt_wall,
            "opt_wall_ci95": [ci_lo, ci_hi],
            "opt_adds_db": opt_adds,
            "opt_tbl_MiB": opt_tb_mb,
            "opt_cache_lvl": cache_level(by_db_tb[opt_wall] / n_inst, cont),
            "first_l3_db": first_l3,
            "first_l2_db": first_l2,
            "l3_vs_opt_pct": l3_slowdown_pct,
        }

    # 5. Repeat-timing dispersion summary
    rep_summary = {}
    for tag in ("rep_solo", "rep_cont"):
        cvs, mms = [], []
        for (tg, ci, db), vals in sorted(reps.items()):
            if tg != tag:
                continue
            assert len(vals) == 10
            mu = sum(vals) / 10.0
            sd = (sum((x - mu) ** 2 for x in vals) / 9.0) ** 0.5
            cvs.append(sd / mu)
            mms.append(max(vals) / min(vals))
        cvs.sort(); mms.sort()
        rep_summary[tag] = {
            "series": len(cvs),
            "median_cv_pct": round(100.0 * cvs[len(cvs) // 2], 2),
            "max_cv_pct": round(100.0 * max(cvs), 2),
            "median_max_min": round(mms[len(mms) // 2], 4),
            "max_max_min": round(max(mms), 4),
        }

    # Verify refutation assertions
    assert sweep_summary["solo_24M_b40_det"]["opt_wall_db"] == 6
    assert sweep_summary["solo_24M_b44_det"]["opt_wall_db"] == 8
    assert sweep_summary["solo_24M_b48_det"]["opt_wall_db"] == 10
    assert sweep_summary["solo_24M_b56_det"]["opt_wall_db"] == 14
    assert sweep_summary["solo_24M_b56_det"]["opt_wall_ci95"] == [14, 14]
    assert sweep_summary["cont_2M_b44_det"]["opt_wall_db"] == 8
    assert sweep_summary["cont_2M_b48_det"]["opt_wall_db"] == 10
    assert sweep_summary["solo_24M_b56_rand"]["opt_wall_db"] == 6

    cw_all.sort()
    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2359",
        "freeze_sha256": freeze_sha,
        "data_sha256": data_sha,
        "curves_certified": total_curves,
        "targets_verified": total_targets,
        "solves_verified_kP_eq_Q": len(rows),
        "traces_verified_exact": len(tchecks),
        "cpu_over_wall_median": round(cw_all[len(cw_all) // 2], 4),
        "cpu_over_wall_p05": round(cw_all[int(0.05 * len(cw_all))], 4),
        "sweeps": sweep_summary,
        "repeat_dispersion": rep_summary,
        "verdict": "refutes",
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
