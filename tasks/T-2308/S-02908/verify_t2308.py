#!/usr/bin/env python3
"""Self-contained stdlib verifier for T-2308:
Prospective held-out test of the rare-period table syndrome at J=8 on 200 fresh tables
(6800..6999, 20 certified 44-bit curves x 10 tables/curve) x 20 fresh salts (SALT_347..SALT_366)
= 4,000 runs to 16,000,000 scalar-class G6 additions.

Scalar-class walk diagnostics only; no wall-clock or o(sqrt(r)) claim.
"""
from __future__ import annotations

import base64
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import random
import zlib

M16 = 16_000_000
DEEP_PROD_MIN = 32_000_000
J_VAL = 8

K1 = 0x9E3779B97F4A7C15
K2 = 0xD1B54A32D192ED03
K3 = 0x94D049BB133111EB
K4 = 0xBF58476D1CE4E5B9
K5 = 0xDB4F0B9175AE2165
K6 = 0xA0761D6478BD642F
TAG_A = 0x63615F73656564
TAG_B = 0x63625F73656564
M64 = (1 << 64) - 1


def sm64(z: int) -> int:
    z = (z + K1) & M64
    z = ((z ^ (z >> 30)) * K4) & M64
    z = ((z ^ (z >> 27)) * K3) & M64
    return (z ^ (z >> 31)) & M64


def rotl64(x: int, k: int) -> int:
    return ((x << k) | (x >> (64 - k))) & M64


def replay_g6_200k(curve: int, J: int, table: int, r: int, lam: int, salt: int) -> tuple[int, int]:
    lam2 = (lam * lam) % r
    lam_sign = 1 if (lam2 + lam + 1) % r == 0 else -1
    jmask = J - 1
    base = 19562026 ^ (((curve + 1) * K1) & M64) ^ ((J * K2) & M64) ^ (((table + 1) * K3) & M64)
    ca = sm64(base ^ TAG_A)
    cb = sm64(rotl64(base, 23) ^ TAG_B)
    offs = []
    for t in range(J):
        hu = sm64(ca ^ (((t + 1) * K5) & M64))
        hv = sm64(cb ^ (((t + 1) * K6) & M64))
        v = (hu ^ hv) % r
        offs.append(v if v else 1)
    raw0 = sm64(ca ^ rotl64(cb, 17) ^ salt)
    s0 = 1 + (raw0 % (r - 1))

    def fold(s: int) -> int:
        if s == 0:
            return 0
        a = (s * lam) % r
        b = (a + s) % r if lam_sign > 0 else (a - s) % r
        x = s if s <= r - s else r - s
        y = a if a <= r - a else r - a
        z = b if b <= r - b else r - b
        return x if (x <= y and x <= z) else (y if y <= z else z)

    state = fold(s0)
    ring = [0] * 16
    head = 0
    hlen = 0
    last_idx = 0
    lag2 = 0
    esc = 0
    for _ in range(200_000):
        hit = 0
        for l in range(2, hlen + 1):
            if ring[(head - (l - 1)) & 15] == state:
                hit = l
                break
        if hit:
            idx = last_idx + 1
            if idx == J:
                idx = 0
            esc += 1
            if hit == 2:
                lag2 += 1
            head = 0
            ring[0] = state
            hlen = 1
        else:
            idx = sm64(state) & jmask
            head = (head + 1) & 15
            ring[head] = state
            if hlen < 12:
                hlen += 1
        last_idx = idx
        nxt = state + offs[idx]
        if nxt >= r:
            nxt -= r
        state = fold(nxt)
    return lag2, esc


def tau_row(l16: int, P: int, mode: str = "floor_clamp1") -> float | None:
    if P < 6:
        return None
    m = (P * l16 + M16 - 1) // M16
    if m < 1:
        return None
    if mode == "float_clamp1":
        cap = (M16 * m) / P
        r = l16 / cap
        if r < 0.5:
            return None
        return max(M16 * (1.0 - r), 1.0)
    cap_i = (M16 * m) // P
    r = l16 / cap_i
    if r < 0.5:
        return None
    if mode == "floor_skip0":
        if l16 >= cap_i:
            return None
        return M16 * (1.0 - r)
    return max(M16 * (1.0 - r), 1.0)


def median(xs: list[float]) -> float:
    s = sorted(xs)
    n = len(s)
    return s[n // 2] if (n % 2 == 1) else 0.5 * (s[n // 2 - 1] + s[n // 2])


def ci95(xs: list[float]) -> list[float]:
    s = sorted(xs)
    n = len(s)
    return [round(s[int(0.025 * (n - 1))], 4), round(s[int(0.975 * (n - 1))], 4)]


def ranks(xs: list[float]) -> list[float]:
    idx = sorted(range(len(xs)), key=lambda i: xs[i])
    out = [0.0] * len(xs)
    i = 0
    while i < len(xs):
        j = i
        while j + 1 < len(xs) and xs[idx[j + 1]] == xs[idx[i]]:
            j += 1
        rv = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            out[idx[k]] = rv
        i = j + 1
    return out


def spearman(xs: list[float], ys: list[float]) -> float:
    rx, ry = ranks(xs), ranks(ys)
    n = len(rx)
    mx, my = sum(rx) / n, sum(ry) / n
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return num / (dx * dy) if (dx > 0 and dy > 0) else 0.0


def eval_split(
    table_runs: list[list[tuple[int, int]]],
    h1_idx: set[int],
    h2_idx: set[int],
    mode: str = "floor_clamp1",
    min_h1_deep: int = 1,
    n_perm: int = 10000,
    n_boot: int = 5000,
    seed: int = 2308,
) -> dict:
    h1_rare, h1_p6, h1_none = [], [], []
    h1_tau_pairs = []
    grp_pairs = {"rare": [], "P6": [], "none": []}

    for t in range(200):
        rs1 = [table_runs[t][si] for si in h1_idx]
        rs2 = [table_runs[t][si] for si in h2_idx]
        d1 = [p for l16, p in rs1 if J_VAL * l16 > DEEP_PROD_MIN and p >= 6]
        d2_cnt = sum(1 for l16, p in rs2 if J_VAL * l16 > DEEP_PROD_MIN and p >= 6)
        if len(d1) >= min_h1_deep:
            if all(p >= 7 for p in d1):
                h1_rare.append(t)
                grp_tag = "rare"
            elif 6 in d1:
                h1_p6.append(t)
                grp_tag = "P6"
            else:
                grp_tag = "other"
        elif not d1:
            h1_none.append(t)
            grp_tag = "none"
        else:
            grp_tag = "other"

        t1 = [tau_row(l16, p, mode) for l16, p in rs1]
        t1 = [math.log2(v) for v in t1 if v is not None]
        if t1:
            m1 = sum(t1) / len(t1)
            h1_tau_pairs.append((m1, d2_cnt))
            if grp_tag in grp_pairs:
                grp_pairs[grp_tag].append((m1, d2_cnt))

    def collect(tbls: list[int]):
        taus, deeps, c_all, c_occ = [], [], [], []
        for t in tbls:
            rs2 = [table_runs[t][si] for si in h2_idx]
            d2 = sum(1 for l16, p in rs2 if J_VAL * l16 > DEEP_PROD_MIN and p >= 6)
            ca = sum(1 for _, p in rs2 if p >= 6)
            t2 = [tau_row(l16, p, mode) for l16, p in rs2]
            t2 = [math.log2(v) for v in t2 if v is not None]
            deeps.append(d2)
            c_all.append(ca)
            c_occ.append(len(t2))
            if t2:
                taus.append(sum(t2) / len(t2))
        return taus, deeps, c_all, c_occ

    rt, rd, rca, rco = collect(h1_rare)
    pt, pd, pca, pco = collect(h1_p6)
    nt, nd, nca, nco = collect(h1_none)

    mr, mp = sum(rt) / len(rt), sum(pt) / len(pt)
    diff = mr - mp
    dr, dp = sum(rd) / len(rd), sum(pd) / len(pd)
    ratio = dr / dp

    rng = random.Random(seed)
    pooled_t = rt + pt
    nr_t, np_t = len(rt), len(pt)
    tot_t = sum(pooled_t)
    ge_1s = ge_2s = 0
    for _ in range(n_perm):
        s1 = sum(rng.sample(pooled_t, nr_t))
        d = s1 / nr_t - (tot_t - s1) / np_t
        if d >= diff - 1e-12:
            ge_1s += 1
        if abs(d) >= abs(diff) - 1e-12:
            ge_2s += 1
    p_tau_1s = (ge_1s + 1) / (n_perm + 1)
    p_tau_2s = (ge_2s + 1) / (n_perm + 1)

    pooled_d = rd + pd
    nr_d, np_d = len(rd), len(pd)
    tot_d = sum(pooled_d)
    le_d = 0
    for _ in range(n_perm):
        s1 = sum(rng.sample(pooled_d, nr_d))
        if (s1 / nr_d - (tot_d - s1) / np_d) <= (dr - dp) + 1e-12:
            le_d += 1
    p_deep_1s = (le_d + 1) / (n_perm + 1)

    b_diffs, b_ratios = [], []
    for _ in range(n_boot):
        br = sum(rt[rng.randrange(nr_t)] for _ in range(nr_t)) / nr_t
        bp = sum(pt[rng.randrange(np_t)] for _ in range(np_t)) / np_t
        b_diffs.append(br - bp)
        bdr = sum(rd[rng.randrange(nr_d)] for _ in range(nr_d)) / nr_d
        bdp = sum(pd[rng.randrange(np_d)] for _ in range(np_d)) / np_d
        b_ratios.append(bdr / bdp)

    xs = [a for a, _ in h1_tau_pairs]
    ys = [b for _, b in h1_tau_pairs]
    rho = spearman(xs, ys)
    # Fast Spearman permutation via precomputed ranks of xs and ys
    rx = ranks(xs)
    ry = ranks(ys)
    n_sp = len(rx)
    mx = sum(rx) / n_sp
    my = sum(ry) / n_sp
    rx_c = [a - mx for a in rx]
    ry_c = [b - my for b in ry]
    den = math.sqrt(sum(a * a for a in rx_c) * sum(b * b for b in ry_c))
    ry_shuf = list(ry_c)
    ge_rho = 0
    for _ in range(n_perm):
        rng.shuffle(ry_shuf)
        r_p = sum(a * b for a, b in zip(rx_c, ry_shuf)) / den
        if abs(r_p) >= abs(rho) - 1e-12:
            ge_rho += 1
    p_rho_2s = (ge_rho + 1) / (n_perm + 1)

    srt = sorted(h1_tau_pairs, key=lambda z: z[0])
    qlen = len(srt)
    quartiles = [round(sum(z[1] for z in srt[i * qlen // 4 : (i + 1) * qlen // 4]) / len(srt[i * qlen // 4 : (i + 1) * qlen // 4]), 3) for i in range(4)]

    sup = (nr_t >= 20) and (diff >= 0.50) and (p_tau_1s < 0.05) and (ratio <= 0.70) and (rho >= -0.15)
    ref = (diff <= 0.15) or (ratio >= 0.90)
    verdict = "supports" if sup else ("refutes" if ref else "inconclusive")

    within_rho = {}
    for k, pts in grp_pairs.items():
        if len(pts) >= 5:
            within_rho[k] = round(spearman([a for a, _ in pts], [b for _, b in pts]), 4)

    return {
        "verdict": verdict,
        "n_rare": nr_d,
        "n_rare_tau": nr_t,
        "n_P6": np_d,
        "n_P6_tau": np_t,
        "n_none": len(h1_none),
        "tau_rare_mean": round(mr, 4),
        "tau_rare_med": round(median(rt), 4),
        "tau_P6_mean": round(mp, 4),
        "tau_P6_med": round(median(pt), 4),
        "tau_diff": round(diff, 4),
        "tau_ratio_2pow": round(2.0 ** diff, 3),
        "tau_boot95": ci95(b_diffs),
        "tau_perm_p1s": round(p_tau_1s, 5),
        "tau_perm_p2s": round(p_tau_2s, 5),
        "deep_rare": round(dr, 4),
        "deep_P6": round(dp, 4),
        "deep_none": round(sum(nd) / len(nd), 4) if nd else 0.0,
        "deep_ratio": round(ratio, 4),
        "deep_boot95": ci95(b_ratios),
        "deep_perm_p1s": round(p_deep_1s, 5),
        "cand_all": [round(sum(rca) / nr_d, 4), round(sum(pca) / np_d, 4)],
        "d_over_c_all": [round(sum(rd) / sum(rca), 4), round(sum(pd) / sum(pca), 4)],
        "cand_occ": [round(sum(rco) / nr_d, 4), round(sum(pco) / np_d, 4)],
        "d_over_c_occ": [round(sum(rd) / sum(rco), 4), round(sum(pd) / sum(pco), 4)],
        "spearman_n": n_sp,
        "spearman_rho": round(rho, 4),
        "spearman_p2s": round(p_rho_2s, 5),
        "h1_tau_q_h2deep": quartiles,
        "within_grp_rho": within_rho,
    }


def main() -> None:
    here = Path(__file__).resolve().parent
    freeze = json.loads((here / "freeze_t2308.json").read_text(encoding="utf-8"))

    # 1. Verify exact artifact SHA-256 hashes & manifest reconstruction
    rs_sha = hashlib.sha256((here / "g6_t2308.rs").read_bytes()).hexdigest()
    assert rs_sha == freeze["engine_rs_sha256"], "g6_t2308.rs sha256 mismatch"

    pack_bytes = (here / "data_pack_t2308.b85").read_bytes()
    assert hashlib.sha256(pack_bytes).hexdigest() == freeze["pack_b85_sha256"], "pack b85 sha256 mismatch"
    raw = zlib.decompress(base64.b85decode("".join(pack_bytes.decode("ascii").split())))
    assert len(raw) == 4000 * 4
    assert hashlib.sha256(raw).hexdigest() == freeze["pack_raw_sha256"], "raw pack sha256 mismatch"

    curves = [(int(r), int(lam)) for _, r, lam in freeze["curves"]]
    assert len(curves) == 20
    salts = freeze["salts"]
    for s in range(347, 367):
        assert salts[str(s)] == f"0x{f'SALT_{s}'.encode('ascii').hex()}"

    job_lines = []
    jid = 0
    for ci in range(20):
        rv, lv = curves[ci]
        for k in range(10):
            tbl = 6800 + 10 * ci + k
            for s in range(347, 367):
                job_lines.append(f"{jid}\t{ci}\t8\t{tbl}\t{rv}\t{lv}\t{salts[str(s)]}\n")
                jid += 1
    assert jid == 4000
    assert hashlib.sha256("".join(job_lines).encode("utf-8")).hexdigest() == freeze["jobs_sha256"]

    # Unpack 4,000 runs into 200 tables x 20 salts
    unpacked = [(raw[4 * i] | (raw[4 * i + 1] << 8) | (raw[4 * i + 2] << 16), raw[4 * i + 3]) for i in range(4000)]
    table_runs = [unpacked[t * 20 : (t + 1) * 20] for t in range(200)]

    # 2. Live 200k Python replay checks (8 fresh T-2308 + 4 T-2037 start0 = 12/12)
    ok_2308 = 0
    for ck in freeze["live_200k_t2308"]:
        rv, lv = curves[ck["curve"]]
        l2, e2 = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, int(ck["salt_hex"], 16))
        assert (l2, e2) == (ck["l200k"], ck["e200k"]), f"T-2308 200k mismatch jid={ck['jid']}"
        assert unpacked[ck["jid"]] == (ck["l16"], ck["detP"]), f"T-2308 pack mismatch jid={ck['jid']}"
        ok_2308 += 1

    ok_2037 = 0
    for ck in freeze["live_200k_t2037"]:
        l2, e2 = replay_g6_200k(ck["curve"], ck["J"], ck["table"], ck["r"], ck["lam"], int(ck["salt_hex"], 16))
        assert (l2, e2) == (ck["l200k"], ck["e200k"]), f"T-2037 200k mismatch ck={ck['ck_id']}"
        ok_2037 += 1

    # 3. Basic dataset integrity
    deep_prods = [J_VAL * l16 for l16, _ in unpacked if J_VAL * l16 > DEEP_PROD_MIN]
    nondeep_prods = [J_VAL * l16 for l16, _ in unpacked if J_VAL * l16 <= DEEP_PROD_MIN]
    deep_ps = [p for l16, p in unpacked if J_VAL * l16 > DEEP_PROD_MIN]
    cand_cnt = sum(1 for _, p in unpacked if p >= 6)
    exact_cap_hits = sum(
        1 for l16, p in unpacked
        if p >= 6 and ((p * l16 + M16 - 1) // M16) >= 1
        and l16 >= (M16 * ((p * l16 + M16 - 1) // M16)) // p
    )
    deep_hist = {str(k): v for k, v in sorted(Counter(deep_ps).items())}

    # 4. Primary split (h1=347..356, h2=357..366) + tau sensitivity
    h1_prim, h2_prim = set(range(10)), set(range(10, 20))
    primary = eval_split(table_runs, h1_prim, h2_prim, mode="floor_clamp1", min_h1_deep=1, n_perm=10000, n_boot=5000, seed=2308)
    sens_float = eval_split(table_runs, h1_prim, h2_prim, mode="float_clamp1", min_h1_deep=1, n_perm=2000, n_boot=2000, seed=2309)
    sens_skip0 = eval_split(table_runs, h1_prim, h2_prim, mode="floor_skip0", min_h1_deep=1, n_perm=2000, n_boot=2000, seed=2310)

    # 5. Secondary splits & strict h1>=2
    strict2 = eval_split(table_runs, h1_prim, h2_prim, mode="floor_clamp1", min_h1_deep=2, n_perm=5000, n_boot=3000, seed=2311)
    eo = eval_split(table_runs, set(range(0, 20, 2)), set(range(1, 20, 2)), n_perm=5000, n_boot=3000, seed=2312)
    oe = eval_split(table_runs, set(range(1, 20, 2)), set(range(0, 20, 2)), n_perm=5000, n_boot=3000, seed=2313)
    alt5_ab = eval_split(table_runs, set(list(range(0, 5)) + list(range(10, 15))), set(list(range(5, 10)) + list(range(15, 20))), n_perm=5000, n_boot=3000, seed=2314)
    alt5_ba = eval_split(table_runs, set(list(range(5, 10)) + list(range(15, 20))), set(list(range(0, 5)) + list(range(10, 15))), n_perm=5000, n_boot=3000, seed=2315)
    rev = eval_split(table_runs, h2_prim, h1_prim, n_perm=5000, n_boot=3000, seed=2316)

    # 6. 1,000 random 10/10 salt splits
    tbl_salt = [
        [
            (J_VAL * l16 > DEEP_PROD_MIN and p >= 6, p, math.log2(tv) if (tv := tau_row(l16, p)) is not None else None)
            for l16, p in table_runs[t]
        ]
        for t in range(200)
    ]
    rng_sp = random.Random(2308)
    r_diffs, r_meds, r_rats = [], [], []
    for _ in range(1000):
        s1 = set(rng_sp.sample(range(20), 10))
        s2 = set(range(20)) - s1
        rt_l, pt_l, rd_l, pd_l = [], [], [], []
        for t in range(200):
            d1 = [tbl_salt[t][si][1] for si in s1 if tbl_salt[t][si][0]]
            if not d1:
                continue
            d2 = sum(1 for si in s2 if tbl_salt[t][si][0])
            t2 = [tbl_salt[t][si][2] for si in s2 if tbl_salt[t][si][2] is not None]
            if all(p >= 7 for p in d1):
                rd_l.append(d2)
                if t2:
                    rt_l.append(sum(t2) / len(t2))
            elif 6 in d1:
                pd_l.append(d2)
                if t2:
                    pt_l.append(sum(t2) / len(t2))
        r_diffs.append(sum(rt_l) / len(rt_l) - sum(pt_l) / len(pt_l))
        r_meds.append(median(rt_l) - median(pt_l))
        r_rats.append((sum(rd_l) / len(rd_l)) / (sum(pd_l) / len(pd_l)))
    r_diffs.sort()
    r_meds.sort()
    r_rats.sort()
    rand1000 = {
        "mean_diff_med": round(r_diffs[500], 4),
        "mean_diff_p05_p95": [round(r_diffs[50], 4), round(r_diffs[950], 4)],
        "mean_diff_gt0": round(sum(x > 0 for x in r_diffs) / 1000, 3),
        "med_diff_med": round(r_meds[500], 4),
        "med_diff_p05_p95": [round(r_meds[50], 4), round(r_meds[950], 4)],
        "med_diff_gt0": round(sum(x > 0 for x in r_meds) / 1000, 3),
        "med_diff_ge05": round(sum(x >= 0.5 for x in r_meds) / 1000, 3),
        "deep_ratio_med": round(r_rats[500], 4),
        "deep_ratio_p05_p95": [round(r_rats[50], 4), round(r_rats[950], 4)],
        "deep_ratio_le07": round(sum(x <= 0.7 for x in r_rats) / 1000, 3),
    }

    # 7. Full 20-salt classification & P6/P7/P8/P9+ channels
    ch_counts = Counter()
    ch_lts = {k: [] for k in ("pure_P6", "rare_locked", "rare_mixed", "P6_rare_mixed", "single_P6", "single_rare", "no_deep")}
    ch_deeps = {k: [] for k in ch_lts}
    rl_p7_n = 0
    p8_tbls = p8_in_mix = 0
    for t in range(200):
        ps = [p for l16, p in table_runs[t] if J_VAL * l16 > DEEP_PROD_MIN and p >= 6]
        ts = [math.log2(tv) for l16, p in table_runs[t] if (tv := tau_row(l16, p)) is not None]
        if not ps:
            ch = "no_deep"
        elif len(ps) == 1:
            ch = "single_P6" if ps[0] == 6 else "single_rare"
        else:
            s = set(ps)
            if s == {6}:
                ch = "pure_P6"
            elif 6 not in s and len(s) == 1:
                ch = "rare_locked"
                if 7 in s:
                    rl_p7_n += 1
            elif 6 not in s:
                ch = "rare_mixed"
            else:
                ch = "P6_rare_mixed"
        if 8 in ps:
            p8_tbls += 1
            if ch == "P6_rare_mixed":
                p8_in_mix += 1
        ch_counts[ch] += 1
        ch_deeps[ch].append(len(ps))
        if ts:
            ch_lts[ch].append(sum(ts) / len(ts))

    ro_lt = ch_lts["rare_locked"] + ch_lts["rare_mixed"] + ch_lts["single_rare"]
    p6_lt = ch_lts["pure_P6"] + ch_lts["P6_rare_mixed"] + ch_lts["single_P6"]
    ro_d = ch_deeps["rare_locked"] + ch_deeps["rare_mixed"] + ch_deeps["single_rare"]
    p6_d = ch_deeps["pure_P6"] + ch_deeps["P6_rare_mixed"] + ch_deeps["single_P6"]
    full20 = {
        "counts": {k: ch_counts[k] for k in ("pure_P6", "rare_locked", "rare_mixed", "P6_rare_mixed", "single_P6", "single_rare", "no_deep")},
        "rare_locked_p7": f"{rl_p7_n}/{ch_counts['rare_locked']}",
        "p8_in_P6_rare_mixed": f"{p8_in_mix}/{p8_tbls}",
        "rare_only_vs_P6_tau_diff": [
            round(sum(ro_lt) / len(ro_lt) - sum(p6_lt) / len(p6_lt), 4),
            round(median(ro_lt) - median(p6_lt), 4),
        ],
        "rare_only_vs_P6_deep_ratio": round((sum(ro_d) / len(ro_d)) / (sum(p6_d) / len(p6_d)), 4),
        "p_deep_counts": {
            "P6": sum(1 for p in deep_ps if p == 6),
            "P7": sum(1 for p in deep_ps if p == 7),
            "P8": sum(1 for p in deep_ps if p == 8),
            "P9+": sum(1 for p in deep_ps if p >= 9),
        },
    }

    # 8. Block & curve-cluster bootstrap stability on primary split
    tbl_info = []
    for t in range(200):
        rs1 = [table_runs[t][si] for si in range(10)]
        rs2 = [table_runs[t][si] for si in range(10, 20)]
        d1 = [p for l16, p in rs1 if J_VAL * l16 > DEEP_PROD_MIN and p >= 6]
        d2 = sum(1 for l16, p in rs2 if J_VAL * l16 > DEEP_PROD_MIN and p >= 6)
        grp = "none" if not d1 else ("rare" if all(p >= 7 for p in d1) else "P6")
        t1 = [math.log2(tv) for l16, p in rs1 if (tv := tau_row(l16, p)) is not None]
        t2 = [math.log2(tv) for l16, p in rs2 if (tv := tau_row(l16, p)) is not None]
        tbl_info.append((t, t // 10, 0 if t < 100 else 1, grp, d2, sum(t1) / len(t1) if t1 else None, sum(t2) / len(t2) if t2 else None))

    def sub_metrics(sub):
        rg = [x for x in sub if x[3] == "rare"]
        pg = [x for x in sub if x[3] == "P6"]
        rt_s = [x[6] for x in rg if x[6] is not None]
        pt_s = [x[6] for x in pg if x[6] is not None]
        diff_s = sum(rt_s) / len(rt_s) - sum(pt_s) / len(pt_s)
        rat_s = (sum(x[4] for x in rg) / len(rg)) / (sum(x[4] for x in pg) / len(pg))
        prs = [(x[5], x[4]) for x in sub if x[5] is not None]
        rho_s = spearman([a for a, _ in prs], [b for _, b in prs])
        return len(rt_s), diff_s, rat_s, rho_s

    blk_stab = {}
    for b, lbl in ((0, "blk0_6800_6899"), (1, "blk1_6900_6999")):
        nrt, d_b, r_b, rh_b = sub_metrics([x for x in tbl_info if x[2] == b])
        blk_stab[lbl] = {"n_rare_tau": nrt, "tau_diff": round(d_b, 4), "deep_ratio": round(r_b, 4), "rho": round(rh_b, 4)}
    for hb, lbl in ((0, "k_0_4"), (1, "k_5_9")):
        nrt, d_b, r_b, rh_b = sub_metrics([x for x in tbl_info if ((x[0] % 10) < 5) == (hb == 0)])
        blk_stab[lbl] = {"n_rare_tau": nrt, "tau_diff": round(d_b, 4), "deep_ratio": round(r_b, 4), "rho": round(rh_b, 4)}

    by_curve = [[x for x in tbl_info if x[1] == ci] for ci in range(20)]
    rng_b = random.Random(230801)
    c_diffs, c_rats, c_rhos = [], [], []
    c_sup = c_ref = 0
    B_CL = 5000
    for _ in range(B_CL):
        samp = [x for ci in (rng_b.randrange(20) for _ in range(20)) for x in by_curve[ci]]
        nrt, d_b, r_b, rh_b = sub_metrics(samp)
        c_diffs.append(d_b)
        c_rats.append(r_b)
        c_rhos.append(rh_b)
        if nrt >= 20 and d_b >= 0.50 and r_b <= 0.70 and rh_b >= -0.15:
            c_sup += 1
        elif d_b <= 0.15 or r_b >= 0.90:
            c_ref += 1

    curve_boot = {
        "B": B_CL,
        "tau_diff_ci95": ci95(c_diffs),
        "tau_ge05_frac": round(sum(x >= 0.5 for x in c_diffs) / B_CL, 4),
        "deep_ratio_ci95": ci95(c_rats),
        "deep_le07_frac": round(sum(x <= 0.7 for x in c_rats) / B_CL, 4),
        "rho_ci95": ci95(c_rhos),
        "p_sup_bars": round(c_sup / B_CL, 4),
        "p_ref_bars": round(c_ref / B_CL, 4),
    }

    def compact_split(d: dict) -> dict:
        return {
            "verdict": d["verdict"],
            "n_rare_tau": d["n_rare_tau"],
            "n_P6_tau": d["n_P6_tau"],
            "tau_diff": d["tau_diff"],
            "tau_p1s": d["tau_perm_p1s"],
            "deep_ratio": d["deep_ratio"],
            "deep_p1s": d["deep_perm_p1s"],
            "rho": d["spearman_rho"],
        }

    out = {
        "task": "T-2308",
        "verdict": primary["verdict"],
        "n_tables": 200,
        "n_salts": 20,
        "n_runs": 4000,
        "validation": {
            "t2037_start0": freeze["t2037_start0_validation"],
            "live_200k_t2308": f"{ok_2308}/8",
            "live_200k_t2037": f"{ok_2037}/4",
            "deep_rows": len(deep_prods),
            "cand_rows_detP_ge6": cand_cnt,
            "nondeep_max_prod": max(nondeep_prods),
            "deep_min_prod": min(deep_prods),
            "deep_detp_min": min(deep_ps),
            "exact_cap_hits": exact_cap_hits,
            "deep_detp_hist": deep_hist,
        },
        "primary_h1_347_356_h2_357_366": primary,
        "tau_sensitivity": {
            "float_clamp1": compact_split(sens_float),
            "floor_skip0": compact_split(sens_skip0),
        },
        "secondary_splits": {
            "strict_h1_ge2": compact_split(strict2),
            "even_to_odd": compact_split(eo),
            "odd_to_even": compact_split(oe),
            "alt5_AB": compact_split(alt5_ab),
            "alt5_BA": compact_split(alt5_ba),
            "reversed_h2_to_h1": compact_split(rev),
        },
        "random_1000_splits": rand1000,
        "full_20salt": full20,
        "block_stability": blk_stab,
        "curve_cluster_boot": curve_boot,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
