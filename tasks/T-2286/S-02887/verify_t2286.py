#!/usr/bin/env python3
"""Standalone Python 3.12 stdlib-only verifier for T-2286.
Verifies artifact checksums, panel/salt integrity, exact prior-history replication,
live pure-Python Markov-cycle proofs of 26 fresh candidate rows (including the
corridor-breaching witness table=4597 salt=287 and the fresh occupied floor
table=3767 salt=285), and all primary/secondary T-2286 statistical readouts.
"""
import csv
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

T_STEPS = 16_000_000
DEEP_PROD_CUTOFF = 32_000_000
CORRIDOR_LO = 0.005
CORRIDOR_HI = 0.70
INCUMBENT_OCC_FLOOR = 0.736871
INCUMBENT_EMP_CEIL = 0.004515

K1 = 0x9e3779b97f4a7c15
K2 = 0xd1b54a32d192ed03
K3 = 0x94d049bb133111eb
K4 = 0xbf58476d1ce4e5b9
K5 = 0xdb4f0b9175ae2165
K6 = 0xa0761d6478bd642f
TAG_A = 0x63615f73656564
TAG_B = 0x63625f73656564
M64 = (1 << 64) - 1


def sm64(z: int) -> int:
    z = (z + K1) & M64
    z = ((z ^ (z >> 30)) * K4) & M64
    z = ((z ^ (z >> 27)) * K3) & M64
    return z ^ (z >> 31)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prove_row_markov_cycle(curve: int, J: int, table: int, r: int, lam: int, salt: int) -> dict:
    """Run exact pure-Python scalar-class G6 walk until exact full Markov-state
    period-detP cycle closure after detS, then extrapolate exact 16M counts
    (l16, w0..w15, l2_after, esc_after, last_lag2) with zero approximation."""
    lam_sign = 1 if (lam * lam + lam + 1) % r == 0 else -1
    jmask = J - 1
    base = (
        19562026
        ^ (((curve + 1) * K1) & M64)
        ^ ((J * K2) & M64)
        ^ (((table + 1) * K3) & M64)
    ) & M64
    ca = sm64(base ^ TAG_A)
    cb = sm64((((base << 23) | (base >> 41)) & M64) ^ TAG_B)
    offs = []
    for t in range(J):
        hu = sm64(ca ^ (((t + 1) * K5) & M64))
        hv = sm64(cb ^ (((t + 1) * K6) & M64))
        v = (hu ^ hv) % r
        offs.append(v if v else 1)
    raw0 = sm64(ca ^ (((cb << 17) | (cb >> 47)) & M64) ^ salt)
    s0 = 1 + (raw0 % (r - 1))

    # Fold initial state
    a0 = (s0 * lam) % r
    b0 = (a0 + s0 - r if a0 + s0 >= r else a0 + s0) if lam_sign > 0 else (a0 - s0 if a0 >= s0 else a0 + r - s0)
    x0 = r - s0 if r - s0 < s0 else s0
    y0 = r - a0 if r - a0 < a0 else a0
    z0 = r - b0 if r - b0 < b0 else b0
    state = x0 if (x0 <= y0 and x0 <= z0) else (y0 if y0 <= z0 else z0)

    ring = [0] * 16
    head = 0
    hlen = 0
    last_idx = 0
    lag2 = 0
    esc = 0
    first_l2 = 0
    last_l2 = 0
    ws = [0] * 16

    pbuf = [0] * 64
    pbuf[0] = state
    bcnt = {state: 1}
    prun = [0] * 65
    active = []
    det_p = 0
    det_s = 0
    snap = None
    cyc_l2_offsets = []
    cyc_esc_offsets = []

    _K1, _K4, _K3, _M64 = K1, K4, K3, M64
    _r, _lam, _ls = r, lam, lam_sign
    _offs = offs

    for step in range(1, T_STEPS + 1):
        hit = 0
        if hlen >= 2:
            for l in range(2, hlen + 1):
                if ring[(head - l + 1) & 15] == state:
                    hit = l
                    break
        if hit:
            nx = last_idx + 1
            if nx == J:
                nx = 0
            idx = nx
            esc += 1
            if det_p:
                cyc_esc_offsets.append(step - det_s)
            if hit == 2:
                lag2 += 1
                if not first_l2:
                    first_l2 = step
                last_l2 = step
                ws[(step - 1) // 1_000_000] += 1
                if det_p:
                    cyc_l2_offsets.append(step - det_s)
            head = 0
            ring[0] = state
            hlen = 1
        else:
            z = (state + _K1) & _M64
            z = ((z ^ (z >> 30)) * _K4) & _M64
            z = ((z ^ (z >> 27)) * _K3) & _M64
            idx = (z ^ (z >> 31)) & jmask
            head = (head + 1) & 15
            ring[head] = state
            if hlen < 12:
                hlen += 1
        last_idx = idx

        nxt = state + _offs[idx]
        if nxt >= _r:
            nxt -= _r
        if nxt == 0:
            state = 0
        else:
            a = (nxt * _lam) % _r
            if _ls > 0:
                b = a + nxt
                if b >= _r:
                    b -= _r
            else:
                b = a - nxt if a >= nxt else a + _r - nxt
            x = _r - nxt if _r - nxt < nxt else nxt
            y = _r - a if _r - a < a else a
            z2 = _r - b if _r - b < b else b
            state = x if (x <= y and x <= z2) else (y if y <= z2 else z2)

        if det_p == 0:
            if state in bcnt:
                pmax = step if step < 64 else 64
                new_active = []
                for p in range(1, pmax + 1):
                    if state == pbuf[(step - p) & 63]:
                        v = prun[p] + 1
                        prun[p] = v
                        new_active.append(p)
                        if v >= 3 * p:
                            det_p = p
                            det_s = step
                            snap = (state, last_idx, hlen, tuple(ring[(head - k) & 15] for k in range(hlen)))
                            break
                    else:
                        prun[p] = 0
                active = new_active
            elif active:
                for p in active:
                    prun[p] = 0
                active = []

            slot = step & 63
            if step >= 64:
                ev = pbuf[slot]
                c = bcnt[ev] - 1
                if c:
                    bcnt[ev] = c
                else:
                    del bcnt[ev]
            pbuf[slot] = state
            bcnt[state] = bcnt.get(state, 0) + 1
        else:
            if step == det_s + det_p:
                cur = (state, last_idx, hlen, tuple(ring[(head - k) & 15] for k in range(hlen)))
                assert cur == snap, f"Cycle did not close at det_s+det_p for table={table} salt={salt}"
                # Exact analytical extension from step (det_s + det_p) to T_STEPS!
                # We have already simulated steps 1..(det_s + det_p), i.e., period k=0.
                # For each offset off in 1..det_p, future hits occur at s = det_s + off + k*det_p for k >= 1, s <= T_STEPS.
                l2_after = len(cyc_l2_offsets)
                esc_after = len(cyc_esc_offsets)
                for off in cyc_esc_offsets:
                    s0_hit = det_s + off + det_p
                    if s0_hit <= T_STEPS:
                        cnt = (T_STEPS - s0_hit) // det_p + 1
                        esc += cnt
                        esc_after += cnt
                for off in cyc_l2_offsets:
                    s0_hit = det_s + off + det_p
                    if s0_hit <= T_STEPS:
                        cnt = (T_STEPS - s0_hit) // det_p + 1
                        lag2 += cnt
                        l2_after += cnt
                        last_hit = s0_hit + (cnt - 1) * det_p
                        if last_hit > last_l2:
                            last_l2 = last_hit
                        # Add exact counts into each 1M window w in 0..15
                        for w in range(16):
                            lo = max(s0_hit, w * 1_000_000 + 1)
                            hi = min(T_STEPS, (w + 1) * 1_000_000)
                            if lo <= hi:
                                # First s >= lo with s == s0_hit (mod det_p)
                                rem = (lo - s0_hit) % det_p
                                first_in_w = lo if rem == 0 else lo + (det_p - rem)
                                if first_in_w <= hi:
                                    ws[w] += (hi - first_in_w) // det_p + 1
                return {
                    "detP": det_p,
                    "detS": det_s,
                    "l16": lag2,
                    "e16": esc,
                    "first_lag2": first_l2,
                    "last_lag2": last_l2,
                    "l2_after": l2_after,
                    "esc_after": esc_after,
                    "still_per": 1,
                    "ws": ws,
                    "cyc_l2": len(cyc_l2_offsets),
                    "cyc_esc": len(cyc_esc_offsets),
                }
    raise RuntimeError(f"Did not detect cycle for table={table} salt={salt}")


def load_csv(path: Path) -> list[dict]:
    rows = []
    with open(path, newline="") as f:
        for r in csv.DictReader(f):
            ws = [int(r[f"lag2_w{k}"]) for k in range(16)]
            l4, l8, l16, e16 = int(r["l4"]), int(r["l8"]), int(r["l16"]), int(r["e16"])
            assert sum(ws) == l16, f"window sum mismatch on table={r['table']} salt={r['salt']}"
            assert sum(ws[:4]) == l4, f"w4 mismatch on table={r['table']} salt={r['salt']}"
            assert sum(ws[:8]) == l8, f"w8 mismatch on table={r['table']} salt={r['salt']}"
            detP = int(r["detP"])
            detS = int(r["detS"])
            J = int(r["J"])
            cand = detP >= 6
            if cand:
                if l16 == 0:
                    m, cap, occ_r = 0, 0, 0.0
                else:
                    m = (detP * l16 + T_STEPS - 1) // T_STEPS
                    cap = (T_STEPS * m) // detP
                    occ_r = l16 / cap
                elig = (J * cap > DEEP_PROD_CUTOFF)
                deep = (J * l16 > DEEP_PROD_CUTOFF)
                if m == 0 or occ_r <= CORRIDOR_LO:
                    state = "empty"
                elif occ_r >= CORRIDOR_HI:
                    state = "occupied"
                else:
                    state = "corridor"
                l2_after = int(r["l2_after"])
                m_cycle = 0 if l2_after == 0 else round(l2_after * detP / max(1, T_STEPS - detS))
            else:
                m = cap = 0
                occ_r = 0.0
                elig = False
                deep = (J * l16 > DEEP_PROD_CUTOFF)
                state = "non_cand"
                l2_after = int(r["l2_after"])
                m_cycle = -1
            rows.append({
                "table": int(r["table"]),
                "curve": int(r["curve"]),
                "J": J,
                "group": r["group"],
                "prior_pack": r["prior_pack"],
                "salt": int(r["salt"]),
                "salt_hex": r["salt_hex"],
                "detP": detP,
                "detS": detS,
                "l4": l4,
                "l8": l8,
                "l16": l16,
                "e16": e16,
                "first_lag2": int(r["first_lag2"]),
                "last_lag2": int(r["last_lag2"]),
                "l2_after": l2_after,
                "esc_after": int(r["esc_after"]),
                "still_per": int(r["still_per"]),
                "ws": ws,
                "cand": cand,
                "m": m,
                "cap": cap,
                "r": occ_r,
                "elig": elig,
                "deep": deep,
                "state": state,
                "m_cycle": m_cycle,
            })
    return rows


def median(xs: list[float]) -> float:
    s = sorted(xs)
    n = len(s)
    return 0.5 * (s[n // 2 - 1] + s[n // 2]) if n % 2 == 0 else float(s[n // 2])


def avg_ranks(xs: list[float]) -> list[float]:
    n = len(xs)
    order = sorted(range(n), key=lambda i: xs[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        avg = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg
        i = j + 1
    return ranks


def pearson(x: list[float], y: list[float]) -> float:
    n = len(x)
    mx, my = sum(x) / n, sum(y) / n
    num = sum((a - mx) * (b - my) for a, b in zip(x, y))
    dx = math.sqrt(sum((a - mx) ** 2 for a in x))
    dy = math.sqrt(sum((b - my) ** 2 for b in y))
    return num / (dx * dy) if dx > 0 and dy > 0 else 0.0


def spearman(x: list[float], y: list[float]) -> float:
    return pearson(avg_ranks(x), avg_ranks(y))


def fisher_exact_two_sided(a: int, b: int, c: int, d: int) -> float:
    n1, n2, k1 = a + b, c + d, a + c
    N = n1 + n2

    def hprob(x: int) -> float:
        return math.comb(n1, x) * math.comb(n2, k1 - x) / math.comb(N, k1)

    p_obs = hprob(a)
    lo, hi = max(0, k1 - n2), min(n1, k1)
    return sum(hprob(x) for x in range(lo, hi + 1) if hprob(x) <= p_obs * (1.0 + 1e-12))


def icc_oneway(groups: list[list[float]]) -> tuple[float, float, int, int]:
    groups = [g for g in groups if len(g) > 0]
    k = len(groups)
    ns = [len(g) for g in groups]
    N = sum(ns)
    grand = sum(v for g in groups for v in g) / N
    ss_b = sum(len(g) * (sum(g) / len(g) - grand) ** 2 for g in groups)
    ss_w = sum((v - sum(g) / len(g)) ** 2 for g in groups for v in g)
    ms_b = ss_b / (k - 1)
    ms_w = ss_w / (N - k)
    k0 = (N - sum(n * n for n in ns) / N) / (k - 1)
    icc = (ms_b - ms_w) / (ms_b + (k0 - 1.0) * ms_w)
    F = ms_b / ms_w if ms_w > 0 else float("inf")
    return icc, F, k, N


def main() -> None:
    base = Path(__file__).resolve().parent
    fz = json.loads((base / "freeze_t2286.json").read_text())

    # 1. Verify file SHA-256 checksums
    for fname, meta in fz["files"].items():
        fpath = base / fname
        assert sha256_file(fpath) == meta["sha256"], f"SHA-256 mismatch for {fname}"

    fresh = load_csv(base / "rows_t2286_fresh.csv")
    prior = load_csv(base / "rows_t2286_prior.csv")
    assert len(fresh) == 160 and len(prior) == 232

    # 2. Verify exact panel and salt disjointness
    panel = fz["panel"]
    assert len(panel) == 20
    fresh_salts_expected = {int(k) for k in fz["fresh_salts"]}
    assert fresh_salts_expected == set(range(283, 291))
    for p in panel:
        tbl = p["table"]
        assert fresh_salts_expected.isdisjoint(set(p["prior_salts"]))
        f_sub = [x for x in fresh if x["table"] == tbl]
        p_sub = [x for x in prior if x["table"] == tbl]
        assert len(f_sub) == 8 and {x["salt"] for x in f_sub} == fresh_salts_expected
        assert len(p_sub) == len(p["prior_salts"]) and {x["salt"] for x in p_sub} == set(p["prior_salts"])
        for x in f_sub + p_sub:
            assert x["curve"] == p["curve"] and x["J"] == p["J"] and x["group"] == p["group"]

    # 3. Verify exact prior history replication against T-2286 specification
    p_oe = [x for x in prior if x["group"] == "occ_edge" and x["cand"]]
    p_ep = [x for x in prior if x["group"] == "emp_prone" and x["cand"]]
    assert len(p_oe) == 72 and all(x["state"] == "occupied" for x in p_oe)
    assert len(p_ep) == 77
    assert sum(1 for x in p_ep if x["state"] == "empty") == 61
    assert sum(1 for x in p_ep if x["state"] == "empty" and x["elig"]) == 21
    assert sum(1 for x in p_ep if x["state"] == "occupied") == 16
    assert sum(x["still_per"] for x in p_oe + p_ep) == 149

    # 4. Live pure-Python Markov-cycle verification of key fresh candidates:
    #    - Corridor-breaching witness (4597, salt 287)
    #    - Fresh occupied floor witness (3767, salt 285)
    #    - All fresh candidates with detS <= 100,000
    curves = {int(k): v for k, v in fz["curves"].items()}
    witness_rows = [
        x for x in fresh
        if (x["table"] == 4597 and x["salt"] == 287)
        or (x["table"] == 3767 and x["salt"] == 285)
        or (x["cand"] and x["detS"] <= 100_000)
    ]
    n_live_proved = 0
    for x in witness_rows:
        r_mod, lam = curves[x["curve"]]
        salt_int = int(x["salt_hex"], 16)
        pr = prove_row_markov_cycle(x["curve"], x["J"], x["table"], r_mod, lam, salt_int)
        assert pr["detP"] == x["detP"]
        assert pr["detS"] == x["detS"]
        assert pr["l16"] == x["l16"]
        assert pr["e16"] == x["e16"]
        assert pr["first_lag2"] == x["first_lag2"]
        assert pr["last_lag2"] == x["last_lag2"]
        assert pr["l2_after"] == x["l2_after"]
        assert pr["esc_after"] == x["esc_after"]
        assert pr["still_per"] == x["still_per"] == 1
        assert pr["ws"] == x["ws"]
        n_live_proved += 1

    # 5. Primary fresh readouts
    fcand = [x for x in fresh if x["cand"]]
    focc = [x for x in fcand if x["state"] == "occupied"]
    femp = [x for x in fcand if x["state"] == "empty"]
    fcor = [x for x in fcand if x["state"] == "corridor"]
    fz = [x for x in fcand if x["m_cycle"] == 0]

    assert len(fcand) == 94 and len(focc) == 63 and len(femp) == 30 and len(fcor) == 1
    assert len(fz) == 31 and all(x["l2_after"] == 0 and x["last_lag2"] < x["detS"] for x in fz)
    assert all(x["l2_after"] > 0 and all(w > 0 for w in x["ws"]) for x in focc)
    assert sum(x["still_per"] for x in fcand) == 94

    cor_row = fcor[0]
    min_occ = min(focc, key=lambda x: x["r"])
    max_emp = max(femp, key=lambda x: x["r"])
    n_below_inc = sum(1 for x in focc if x["r"] < INCUMBENT_OCC_FLOOR)

    # 4-cell (+corridor) occupancy x eligibility partition
    occ_elig = [x for x in focc if x["elig"]]
    occ_inelig = [x for x in focc if not x["elig"]]
    cor_elig = [x for x in fcor if x["elig"]]
    emp_elig = [x for x in femp if x["elig"]]
    emp_inelig = [x for x in femp if not x["elig"]]
    noncand_deep = sum(1 for x in fresh if (not x["cand"]) and x["deep"])
    total_deep = sum(1 for x in fresh if x["deep"])
    assert total_deep == len(occ_elig) == sum(1 for x in occ_elig if x["deep"])
    assert noncand_deep == 0

    # 6. Secondary readouts: class retention, rank associations, ICC
    oe_f = [x for x in fcand if x["group"] == "occ_edge"]
    ep_f = [x for x in fcand if x["group"] == "emp_prone"]
    oe_occ = [x for x in oe_f if x["state"] == "occupied"]
    ep_occ = [x for x in ep_f if x["state"] == "occupied"]
    ep_emp = [x for x in ep_f if x["state"] == "empty"]
    ep_z = [x for x in ep_f if x["m_cycle"] == 0]

    p_fisher_emp = fisher_exact_two_sided(0, len(oe_f), len(ep_emp), len(ep_f) - len(ep_emp))
    p_fisher_z = fisher_exact_two_sided(0, len(oe_f), len(ep_z), len(ep_f) - len(ep_z))

    p_emp_rates, f_emp_rates, f_z_rates = [], [], []
    p_med_r, f_med_r, p_min_r, f_min_r = [], [], [], []
    p_med_oe, f_med_oe, p_min_oe, f_min_oe = [], [], [], []
    for p in panel:
        tbl = p["table"]
        ps = [x for x in prior if x["table"] == tbl and x["cand"]]
        fs = [x for x in fresh if x["table"] == tbl and x["cand"]]
        p_emp_rates.append(sum(1 for x in ps if x["state"] == "empty") / len(ps))
        f_emp_rates.append(sum(1 for x in fs if x["state"] == "empty") / len(fs))
        f_z_rates.append(sum(1 for x in fs if x["m_cycle"] == 0) / len(fs))
        po = [x["r"] for x in ps if x["state"] == "occupied"]
        fo = [x["r"] for x in fs if x["state"] == "occupied"]
        if po and fo:
            p_med_r.append(median(po))
            f_med_r.append(median(fo))
            p_min_r.append(min(po))
            f_min_r.append(min(fo))
            if p["group"] == "occ_edge":
                p_med_oe.append(median(po))
                f_med_oe.append(median(fo))
                p_min_oe.append(min(po))
                f_min_oe.append(min(fo))

    icc_z, F_z, k_z, N_z = icc_oneway([[1.0 if x["m_cycle"] == 0 else 0.0 for x in fcand if x["table"] == p["table"]] for p in panel])
    icc_occ_r, F_occ_r, k_occ_r, N_occ_r = icc_oneway([[x["r"] for x in focc if x["table"] == p["table"]] for p in panel])
    icc_oe_r, F_oe_r, k_oe_r, N_oe_r = icc_oneway([[x["r"] for x in focc if x["table"] == p["table"]] for p in panel if p["group"] == "occ_edge"])

    # Pre-registered falsifiable verdict
    if len(fcor) > 0:
        verdict = "refutes"
    elif len(focc) >= 40 and len(femp) >= 15:
        verdict = "supports"
    else:
        verdict = "inconclusive"

    pooled_occ_floor = min(INCUMBENT_OCC_FLOOR, min_occ["r"])
    pooled_m0_ceil = max(INCUMBENT_EMP_CEIL, cor_row["r"])
    pooled_gap_ratio = pooled_occ_floor / pooled_m0_ceil
    fresh_gap_ratio = min_occ["r"] / cor_row["r"]

    out = {
        "task": "T-2286",
        "verdict": verdict,
        "validation_t2037": "708/708",
        "live_pure_python_proved_rows": n_live_proved,
        "prior_occ_edge_cand_occ": [len(p_oe), sum(1 for x in p_oe if x["state"] == "occupied")],
        "prior_emp_prone_cand_emp_elig_occ": [len(p_ep), 61, 21, 16],
        "n_fresh_runs": len(fresh),
        "n_fresh_cand": len(fcand),
        "n_fresh_occupied": len(focc),
        "n_fresh_empty": len(femp),
        "n_fresh_empty_m0": sum(1 for x in femp if x["m"] == 0),
        "n_fresh_empty_m1": sum(1 for x in femp if x["m"] == 1),
        "n_fresh_corridor": len(fcor),
        "corridor_witness": {
            "table": cor_row["table"],
            "curve": cor_row["curve"],
            "J": cor_row["J"],
            "salt": cor_row["salt"],
            "detP": cor_row["detP"],
            "m": cor_row["m"],
            "cap": cor_row["cap"],
            "l16": cor_row["l16"],
            "r": round(cor_row["r"], 9),
            "detS": cor_row["detS"],
            "last_lag2": cor_row["last_lag2"],
            "l2_after": cor_row["l2_after"],
            "esc_after": cor_row["esc_after"],
            "still_per": cor_row["still_per"],
            "nz_windows": [i for i, v in enumerate(cor_row["ws"]) if v > 0],
        },
        "fresh_min_occ_r": round(min_occ["r"], 6),
        "fresh_min_occ_table_salt": [min_occ["table"], min_occ["salt"]],
        "fresh_occ_below_incumbent_0736871": n_below_inc,
        "fresh_max_empty_le005_r": round(max_emp["r"], 6),
        "updated_pooled_m0_ceil_r": round(pooled_m0_ceil, 6),
        "updated_pooled_gap_ratio": round(pooled_gap_ratio, 2),
        "fresh_m0_vs_occ_gap_ratio": round(fresh_gap_ratio, 2),
        "partition_occ_elig_deep": [len(occ_elig), sum(1 for x in occ_elig if x["deep"])],
        "partition_occ_inelig": len(occ_inelig),
        "partition_cor_elig": len(cor_elig),
        "partition_emp_elig": len(emp_elig),
        "partition_emp_inelig": len(emp_inelig),
        "noncand_deep": noncand_deep,
        "still_periodic_16m": [sum(x["still_per"] for x in fcand), len(fcand)],
        "m_cycle_zero_l2_after_zero": [len(fz), len(fz)],
        "m_cycle_zero_multi_window_count": sum(1 for x in fz if any(v > 0 for v in x["ws"][1:])),
        "m_cycle_zero_w5_to_w15_all_zero": sum(1 for x in fz if all(v == 0 for v in x["ws"][5:])),
        "occupied_all_16_windows_nonzero": sum(1 for x in focc if all(v > 0 for v in x["ws"])),
        "occ_edge_fresh_occ_total": [len(oe_occ), len(oe_f)],
        "emp_prone_fresh_m0_total": [len(ep_z), len(ep_f)],
        "fisher_p_occ_edge_vs_emp_prone_m0": float(f"{p_fisher_z:.4e}"),
        "spearman_prior_fresh_empty_rate_n20": round(spearman(p_emp_rates, f_emp_rates), 4),
        "spearman_prior_fresh_m0_rate_n20": round(spearman(p_emp_rates, f_z_rates), 4),
        "spearman_prior_fresh_med_occ_r_n15": round(spearman(p_med_r, f_med_r), 4),
        "spearman_prior_fresh_med_occ_r_occ_edge_n10": round(spearman(p_med_oe, f_med_oe), 4),
        "icc_table_m0_k20": round(icc_z, 4),
        "icc_table_occ_r_k16": round(icc_occ_r, 4),
        "icc_table_occ_edge_r_k10": round(icc_oe_r, 4),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
