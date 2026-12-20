#!/usr/bin/env python3
"""Self-contained pure-Python stdlib verifier for T-2293.

Checks artifact integrity (SHA-256), validates the fresh 4,800-run grid
(tables 6400..6799, salts 315..326), live-executes 30 stratified scalar-class
G6 witnesses in pure Python (16 exact 16M Markov cycle-closure proofs + 14
exact 200k runs including 6 T-2037 checkpoints), and recomputes all
pre-registered primary, within-J, secondary, and mechanistic statistics.
"""

import base64
import csv
import hashlib
import json
import lzma
import math
import random
import struct
from collections import Counter, defaultdict
from pathlib import Path

EXPECTED_SHA256 = {
    "rows_t2293.lzma.b85": "30d634b3db261e4d2aa48a0cdaf5d1f9065f5a211688dda42e7af12ac3fbcd74",
    "specs_t2293.csv": "826db01018dfac08aa21fa408e0cadb9a557732e6fd937f72789db8948305a0c",
    "salts_t2293.txt": "66e579d89fd15b3a5fcb45a0ed8c0dd83e95655751f363b3d550cc5f7bfe57c6",
    "witnesses_t2293.csv": "44b2d04c8061469645985da3ad813fba761759a2c23c559362d48aa3fcd66125",
    "freeze_t2293.json": "36b1d4c594ab2a3ceb3d7d7d0755c6269a233bbe6d35ecd72bd6d2cd4beacfe6",
    "g6_t2293.rs": "01b3f42228bab142354adc9605ff7cee1c129faed6623ab077fc25e31503116b",
}

MASK64 = 0xFFFFFFFFFFFFFFFF
K1 = 0x9E3779B97F4A7C15
K2 = 0xD1B54A32D192ED03
K3 = 0x94D049BB133111EB
K4 = 0xBF58476D1CE4E5B9
K5 = 0xDB4F0B9175AE2165
K6 = 0xA0761D6478BD642F
TAG_A = 0x63615F73656564
TAG_B = 0x63625F73656564


def sm64(z):
    z = (z + K1) & MASK64
    z = ((z ^ (z >> 30)) * K4) & MASK64
    z = ((z ^ (z >> 27)) * K3) & MASK64
    return z ^ (z >> 31)


def rotl64(x, k):
    return ((x << k) | (x >> (64 - k))) & MASK64


def fold_mu6(s, r, lam, lam_sign):
    if s == 0:
        return 0
    a = (s * lam) % r
    if lam_sign > 0:
        b = a + s
        if b >= r:
            b -= r
    else:
        b = a - s if a >= s else a + r - s
    x = s if s <= r - s else r - s
    y = a if a <= r - a else r - a
    z = b if b <= r - b else r - b
    m = x if x < y else y
    return m if m < z else z


def run_g6_live(curve, J, table, r, lam, salt, mode):
    """Exact pure-Python G6 walk:
    - mode == 'prefix200k': runs 200,000 steps and returns (l200k, e200k).
    - mode == 'exact16m': runs until sustained-3P triggers and exact full
      Markov-state cycle closure (state, last_idx, hist) is proven, then
      computes exact (l4, l8, l16, detP, S) via exact modular period arithmetic.
    """
    lam2 = (lam * lam) % r
    if (lam2 + lam + 1) % r == 0:
        lam_sign = 1
    elif (lam2 + r - lam + 1) % r == 0:
        lam_sign = -1
    else:
        raise ValueError(f"Bad lambda for r={r}")

    base = (
        19562026
        ^ (((curve + 1) * K1) & MASK64)
        ^ ((J * K2) & MASK64)
        ^ (((table + 1) * K3) & MASK64)
    )
    ca = sm64(base ^ TAG_A)
    cb = sm64(rotl64(base, 23) ^ TAG_B)

    offs = [0] * J
    for t in range(J):
        hu = sm64(ca ^ (((t + 1) * K5) & MASK64))
        hv = sm64(cb ^ (((t + 1) * K6) & MASK64))
        v = (hu ^ hv) % r
        offs[t] = 1 if v == 0 else v

    raw0 = sm64(ca ^ rotl64(cb, 17) ^ salt)
    s0 = 1 + (raw0 % (r - 1))
    state = fold_mu6(s0, r, lam, lam_sign)

    jmask = J - 1
    ring = [0] * 16
    head = 0
    hlen = 0
    last_idx = 0
    lag2 = 0
    esc = 0

    if mode == "prefix200k":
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
            state = fold_mu6(nxt, r, lam, lam_sign)
        return {"l200k": lag2, "e200k": esc}

    # mode == "exact16m"
    pbuf = [0] * 64
    bcnt = [0] * 1024
    pbuf[0] = state
    bcnt[state & 1023] = 1
    prun = [0] * 65
    active_mask = 0
    det_p = 0
    det_s = 0

    # After det_p triggers, record full Markov snapshots to prove exact cycle closure
    seen_full = {}
    lag2_hist = {}
    step = 0
    max_probe = 500_000
    while step < max_probe:
        step += 1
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
        state = fold_mu6(nxt, r, lam, lam_sign)

        if det_p == 0:
            h_new = state & 1023
            if bcnt[h_new]:
                pmax = step if step < 64 else 64
                new_mask = 0
                for p in range(1, pmax + 1):
                    if state == pbuf[(step - p) & 63]:
                        v = prun[p] + 1
                        prun[p] = v
                        new_mask |= 1 << (p - 1)
                        if v >= 3 * p:
                            det_p = p
                            det_s = step
                            break
                    else:
                        prun[p] = 0
                active_mask = new_mask
            elif active_mask:
                m = active_mask
                while m:
                    lsb = m & -m
                    prun[lsb.bit_length()] = 0
                    m ^= lsb
                active_mask = 0
            slot = step & 63
            if step >= 64:
                bcnt[pbuf[slot] & 1023] -= 1
            pbuf[slot] = state
            bcnt[h_new] += 1
        else:
            snap = (state, last_idx, tuple(ring[(head - k) & 15] for k in range(hlen)))
            lag2_hist[step] = lag2
            if snap in seen_full:
                t1 = seen_full[snap]
                cyc_len = step - t1
                cyc_hits = [lag2_hist[t1 + k] - lag2_hist[t1 + k - 1] for k in range(1, cyc_len + 1)]
                m_cyc = sum(cyc_hits)

                def exact_lag2(W):
                    if W <= step:
                        return lag2_hist[W]
                    rem = W - t1
                    q, rem_r = divmod(rem, cyc_len)
                    return lag2_hist[t1] + q * m_cyc + sum(cyc_hits[:rem_r])

                return {
                    "l4": exact_lag2(4_000_000),
                    "l8": exact_lag2(8_000_000),
                    "l16": exact_lag2(16_000_000),
                    "detP": det_p,
                    "S": det_s,
                    "cyc_len": cyc_len,
                    "m_cyc": m_cyc,
                }
            seen_full[snap] = step

    raise RuntimeError(f"Cycle closure not reached within {max_probe} steps (detP={det_p}, S={det_s})")


def rankdata(xs):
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


def pearson(x, y):
    n = len(x)
    mx = sum(x) / n
    my = sum(y) / n
    num = sum((a - mx) * (b - my) for a, b in zip(x, y))
    dx = math.sqrt(sum((a - mx) ** 2 for a in x))
    dy = math.sqrt(sum((b - my) ** 2 for b in y))
    return num / (dx * dy) if dx > 0 and dy > 0 else float("nan")


def spearman(x, y):
    return pearson(rankdata(x), rankdata(y))


def median(xs):
    s = sorted(xs)
    n = len(s)
    return 0.5 * (s[n // 2 - 1] + s[n // 2]) if n % 2 == 0 else float(s[n // 2])


def quantile(xs, q):
    s = sorted(xs)
    pos = q * (len(s) - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    return s[lo] if lo == hi else s[lo] + (pos - lo) * (s[hi] - s[lo])


def ols(X, y):
    p = len(X[0])
    n = len(X)
    A = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(p)] for a in range(p)]
    b = [sum(X[i][a] * y[i] for i in range(n)) for a in range(p)]
    M = [A[r][:] + [b[r]] for r in range(p)]
    for col in range(p):
        piv = max(range(col, p), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        for c in range(col, p + 1):
            M[col][c] /= div
        for r in range(p):
            if r != col:
                fac = M[r][col]
                for c in range(col, p + 1):
                    M[r][c] -= fac * M[col][c]
    beta = [M[r][p] for r in range(p)]
    yhat = [sum(X[i][c] * beta[c] for c in range(p)) for i in range(n)]
    my = sum(y) / n
    sst = sum((yi - my) ** 2 for yi in y)
    ssr = sum((y[i] - yhat[i]) ** 2 for i in range(n))
    return beta, 1.0 - ssr / sst


def icc_oneway(groups_dict):
    groups = [v for v in groups_dict.values() if len(v) >= 2]
    k = len(groups)
    N = sum(len(g) for g in groups)
    grand = sum(x for g in groups for x in g) / N
    ssb = sum(len(g) * (sum(g) / len(g) - grand) ** 2 for g in groups)
    ssw = sum((x - sum(g) / len(g)) ** 2 for g in groups for x in g)
    msb = ssb / (k - 1)
    msw = ssw / (N - k)
    k0 = (N - sum(len(g) ** 2 for g in groups) / N) / (k - 1)
    return {
        "k_tables": k,
        "N_rows": N,
        "icc": round((msb - msw) / (msb + (k0 - 1.0) * msw), 6),
    }


def boot_spearman(items, seed=20261219, reps=2000):
    xs = [d["x_p0"] for d in items]
    ys = [d["y_zD"] for d in items]
    rho = spearman(xs, ys)
    pr = pearson(xs, ys)
    n = len(items)

    rng_t = random.Random(seed)
    t_boots = []
    for _ in range(reps):
        idxs = [rng_t.randrange(n) for _ in range(n)]
        val = spearman([xs[i] for i in idxs], [ys[i] for i in idxs])
        if not math.isnan(val):
            t_boots.append(val)

    by_curve = defaultdict(list)
    for d in items:
        by_curve[d["curve"]].append(d)
    cids = sorted(by_curve.keys())
    nc = len(cids)
    rng_c = random.Random(seed)
    c_boots = []
    for _ in range(reps):
        bx, by = [], []
        for _c in range(nc):
            for d in by_curve[rng_c.choice(cids)]:
                bx.append(d["x_p0"])
                by.append(d["y_zD"])
        val = spearman(bx, by)
        if not math.isnan(val):
            c_boots.append(val)

    return {
        "n_tables": n,
        "n_curves": nc,
        "spearman": round(rho, 6),
        "pearson": round(pr, 6),
        "table_ci95": [round(quantile(t_boots, 0.025), 6), round(quantile(t_boots, 0.975), 6)],
        "curve_ci95": [round(quantile(c_boots, 0.025), 6), round(quantile(c_boots, 0.975), 6)],
    }


def main():
    base = Path(__file__).resolve().parent

    # 1. Verify exact SHA-256 of all 6 artifacts
    sha_ok = 0
    for fname, exp in EXPECTED_SHA256.items():
        got = hashlib.sha256((base / fname).read_bytes()).hexdigest()
        if got != exp:
            raise AssertionError(f"SHA-256 mismatch for {fname}: got {got} != {exp}")
        sha_ok += 1

    # 2. Load & validate specs (400 tables 6400..6799) and salts (315..326)
    with open(base / "specs_t2293.csv") as f:
        specs = [{k: int(v) for k, v in r.items()} for r in csv.DictReader(f)]
    assert len(specs) == 400
    for i, sp in enumerate(specs):
        assert sp["idx"] == i
        exp_J = 32 if i < 200 else 64
        exp_base = 6400 if exp_J == 32 else 6600
        exp_c = (i % 200) // 10
        exp_k = i % 10
        assert sp["J"] == exp_J and sp["curve"] == exp_c and sp["table"] == exp_base + 10 * exp_c + exp_k

    salts = []
    for ln in (base / "salts_t2293.txt").read_text().splitlines():
        if ln.strip():
            name, hx = ln.strip().split(",")
            salts.append((name, int(hx, 16)))
    assert len(salts) == 12
    for idx, snum in enumerate(range(315, 327)):
        assert salts[idx][0] == f"salt{snum}"
        assert salts[idx][1] == int.from_bytes(f"SALT_{snum}".encode("ascii"), "big")

    # 3. Unpack 4,800 rows
    raw = lzma.decompress(base64.b85decode("".join((base / "rows_t2293.lzma.b85").read_text().split())))
    assert raw[:8] == b"T2293R01"
    n_rows = struct.unpack("<Q", raw[8:16])[0]
    assert n_rows == 4800 and len(raw) == 16 + 17 * 4800

    rows = []
    jid = 0
    for sp in specs:
        for s_i, (sname, _) in enumerate(salts):
            l4, l8, l16, detP, S = struct.unpack_from("<IIIBI", raw, 16 + 17 * jid)
            prod = sp["J"] * l16
            cls = "clean" if prod <= 3_200_000 else ("mild" if prod <= 32_000_000 else "deep")
            rows.append({
                "jid": jid, "curve": sp["curve"], "J": sp["J"], "table": sp["table"],
                "salt": sname, "l4": l4, "l8": l8, "l16": l16, "detP": detP, "S": S,
                "prod": prod, "cls": cls,
            })
            jid += 1

    # 4. Live-execute all 30 stratified pure-Python G6 witnesses
    with open(base / "witnesses_t2293.csv") as f:
        wits = list(csv.DictReader(f))
    assert len(wits) == 30
    live_exact16m = 0
    live_prefix200k = 0
    live_t2037 = 0
    live_mismatches = 0
    for w in wits:
        kind = w["kind"]
        mode = w["mode"]
        w_jid = int(w["jid"])
        res = run_g6_live(
            int(w["curve"]), int(w["J"]), int(w["table"]),
            int(w["r"]), int(w["lam"]), int(w["salt_hex"], 16), mode
        )
        if mode == "exact16m":
            exp_t = (int(w["l4"]), int(w["l8"]), int(w["l16"]), int(w["detP"]), int(w["S"]))
            got_t = (res["l4"], res["l8"], res["l16"], res["detP"], res["S"])
            packed_r = rows[w_jid]
            pack_t = (packed_r["l4"], packed_r["l8"], packed_r["l16"], packed_r["detP"], packed_r["S"])
            if got_t != exp_t or got_t != pack_t:
                live_mismatches += 1
            live_exact16m += 1
        else:
            if res["l200k"] != int(w["l200k"]) or res["e200k"] != int(w["e200k"]):
                live_mismatches += 1
            if kind == "T2037_ck":
                live_t2037 += 1
            else:
                packed_r = rows[w_jid]
                if packed_r["l16"] != int(w["l16"]) or packed_r["detP"] != int(w["detP"]):
                    live_mismatches += 1
                live_prefix200k += 1
    assert live_mismatches == 0, f"Live mismatches: {live_mismatches}"

    # 5. Branch census
    dead_all = [r for r in rows if r["l4"] == r["l8"] == r["l16"]]
    late_dead = [r for r in rows if r["l4"] < r["l8"] == r["l16"]]
    p0_act = [r for r in rows if r["detP"] == 0 and r["l16"] > 0]
    p4_dead = [r for r in rows if r["detP"] == 4 and r["l4"] == r["l8"] == r["l16"] and r["l4"] > 0]
    p4_dead_zero = [r for r in rows if r["detP"] == 4 and r["l4"] == r["l8"] == r["l16"] == 0]
    act_ge6 = [r for r in rows if r["detP"] >= 6 and r["l16"] > r["l8"]]
    dead_ge6 = [r for r in rows if r["detP"] >= 6 and r["l4"] == r["l8"] == r["l16"]]
    p5_dead = [r for r in rows if r["detP"] == 5 and r["l4"] == r["l8"] == r["l16"]]
    cls_all = Counter(r["cls"] for r in rows)

    # 6. Per-table aggregations (frozen natural-log formulas)
    tbl_info = {sp["table"]: sp for sp in specs}
    p0_by_tbl = defaultdict(list)
    p0_rate_by_tbl = defaultdict(list)
    for r in p0_act:
        rate = r["l16"] / 16_000_000.0
        p0_by_tbl[r["table"]].append(math.log(rate))
        p0_rate_by_tbl[r["table"]].append(rate)

    zD_by_tbl = defaultdict(list)
    ln_l4_S_by_tbl = defaultdict(list)
    for r in p4_dead:
        zD = math.log(r["l4"]) - (-2.187 + 0.979 * math.log(r["S"]) - 0.579 * math.log2(r["J"]))
        zD_by_tbl[r["table"]].append(zD)
        ln_l4_S_by_tbl[r["table"]].append(math.log(r["l4"] / r["S"]))

    zA_by_tbl = defaultdict(list)
    b3_raw_by_tbl = defaultdict(list)
    b3_corr_by_tbl = defaultdict(list)
    act_meta_by_tbl = defaultdict(list)
    m_exact_agree = 0
    for r in act_ge6:
        P = r["detP"]
        m = math.ceil(P * r["l16"] / 16_000_000.0)
        m_tail = round(P * (r["l16"] - r["l8"]) / 8_000_000.0)
        if m == m_tail:
            m_exact_agree += 1
        delta = r["S"] - (16_000_000.0 - P * r["l16"] / m)
        assert delta > 0 and r["S"] > 0
        zA = math.log(delta) - (0.276 + 0.669 * math.log(r["S"]))
        zA_by_tbl[r["table"]].append(zA)
        b3_raw_by_tbl[r["table"]].append(math.log((m / P) * delta / r["S"]))
        tau = r["S"] - 3 * P
        lpre = (m / P) * (delta - 3 * P)
        if tau > 0 and lpre > 0:
            b3_corr_by_tbl[r["table"]].append(math.log(lpre / tau))
        act_meta_by_tbl[r["table"]].append((math.log(r["S"]), m / P, math.log(r["l16"]), float(P)))

    # 7. Primary endpoint + within-J robustness
    shared_tbls = sorted(set(p0_by_tbl) & set(zD_by_tbl))
    shared_items = []
    for t in shared_tbls:
        sp = tbl_info[t]
        shared_items.append({
            "table": t, "curve": sp["curve"], "J": sp["J"],
            "x_p0": sum(p0_by_tbl[t]) / len(p0_by_tbl[t]),
            "y_zD": sum(zD_by_tbl[t]) / len(zD_by_tbl[t]),
            "y_ln_l4_S": sum(ln_l4_S_by_tbl[t]) / len(ln_l4_S_by_tbl[t]),
        })

    primary = boot_spearman(shared_items, seed=20261219, reps=2000)
    within_32 = boot_spearman([d for d in shared_items if d["J"] == 32], seed=20261219, reps=2000)
    within_64 = boot_spearman([d for d in shared_items if d["J"] == 64], seed=20261219, reps=2000)

    # Pre-registered verdict logic
    n_sh = primary["n_tables"]
    rho_p = primary["spearman"]
    t_lo, t_hi = primary["table_ci95"]
    c_lo, c_hi = primary["curve_ci95"]
    if n_sh >= 20 and rho_p >= 0.35 and t_lo > 0 and c_lo > 0:
        verdict = "supports"
    elif n_sh >= 20 and (rho_p <= 0.10 or (t_hi <= 0.15 and c_hi <= 0.15)):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    # J-adjusted correlations
    x_adj, y_adj = [], []
    for J in (32, 64):
        sub = [d for d in shared_items if d["J"] == J]
        mx = sum(d["x_p0"] for d in sub) / len(sub)
        my = sum(d["y_zD"] for d in sub) / len(sub)
        for d in sub:
            x_adj.append(d["x_p0"] - mx)
            y_adj.append(d["y_zD"] - my)

    # 8. Secondary endpoints
    # 8a. Exploratory P0 vs active P>=6 zA
    sh_p0a = sorted(set(p0_by_tbl) & set(zA_by_tbl))
    x0a = [sum(p0_by_tbl[t]) / len(p0_by_tbl[t]) for t in sh_p0a]
    y0a = [sum(zA_by_tbl[t]) / len(zA_by_tbl[t]) for t in sh_p0a]
    sh_p0a_32 = [t for t in sh_p0a if tbl_info[t]["J"] == 32]
    sh_p0a_64 = [t for t in sh_p0a if tbl_info[t]["J"] == 64]

    # 8b. Dead-active overlap zD vs zA
    sh_da = sorted(set(zD_by_tbl) & set(zA_by_tbl))
    xda = [sum(zD_by_tbl[t]) / len(zD_by_tbl[t]) for t in sh_da]
    yda = [sum(zA_by_tbl[t]) / len(zA_by_tbl[t]) for t in sh_da]
    sh_da_32 = [t for t in sh_da if tbl_info[t]["J"] == 32]
    sh_da_64 = [t for t in sh_da if tbl_info[t]["J"] == 64]

    # 8c. P0 log-rate ICC
    icc_pool = icc_oneway(p0_by_tbl)
    icc_32 = icc_oneway({t: v for t, v in p0_by_tbl.items() if tbl_info[t]["J"] == 32})
    icc_64 = icc_oneway({t: v for t, v in p0_by_tbl.items() if tbl_info[t]["J"] == 64})

    # 8d. J64/J32 P0 median rate ratio
    r32_row = [r["l16"] / 16_000_000.0 for r in p0_act if r["J"] == 32]
    r64_row = [r["l16"] / 16_000_000.0 for r in p0_act if r["J"] == 64]
    r32_tbl = [sum(p0_rate_by_tbl[t]) / len(p0_rate_by_tbl[t]) for t in p0_rate_by_tbl if tbl_info[t]["J"] == 32]
    r64_tbl = [sum(p0_rate_by_tbl[t]) / len(p0_rate_by_tbl[t]) for t in p0_rate_by_tbl if tbl_info[t]["J"] == 64]

    # 8e. Fresh P4-dead OLS fit & active startup OLS fit
    beta_p4, r2_p4 = ols([[1.0, math.log(r["S"]), math.log2(r["J"])] for r in p4_dead], [math.log(r["l4"]) for r in p4_dead])
    beta_act, r2_act = ols(
        [[1.0, math.log(r["S"])] for r in act_ge6],
        [math.log(r["S"] - (16_000_000.0 - r["detP"] * r["l16"] / math.ceil(r["detP"] * r["l16"] / 16_000_000.0))) for r in act_ge6],
    )

    # 8f. Mechanistic three-branch conservation identities
    mech_b2_x = [d["x_p0"] for d in shared_items]
    mech_b2_y = [d["y_ln_l4_S"] for d in shared_items]
    mech_b2_rat = [math.exp(b - a) for a, b in zip(mech_b2_x, mech_b2_y)]

    mech_b3_x = [sum(p0_by_tbl[t]) / len(p0_by_tbl[t]) for t in sh_p0a]
    mech_b3_y = [sum(b3_raw_by_tbl[t]) / len(b3_raw_by_tbl[t]) for t in sh_p0a]
    mech_b3_rat = [math.exp(b - a) for a, b in zip(mech_b3_x, mech_b3_y)]

    sh_b3c = sorted(set(p0_by_tbl) & set(b3_corr_by_tbl))
    mech_b3c_x = [sum(p0_by_tbl[t]) / len(p0_by_tbl[t]) for t in sh_b3c]
    mech_b3c_y = [sum(b3_corr_by_tbl[t]) / len(b3_corr_by_tbl[t]) for t in sh_b3c]
    mech_b3c_rat = [math.exp(b - a) for a, b in zip(mech_b3c_x, mech_b3c_y)]

    out = {
        "task": "T-2293",
        "verdict": verdict,
        "sha256_verified": sha_ok,
        "grid_rows": len(rows),
        "grid_specs": len(specs),
        "grid_salts": len(salts),
        "live_exact16m_verified": live_exact16m,
        "live_prefix200k_verified": live_prefix200k,
        "live_t2037_verified": live_t2037,
        "live_mismatches": live_mismatches,
        "clean_rows": cls_all["clean"],
        "mild_rows": cls_all["mild"],
        "deep_rows": cls_all["deep"],
        "dead_rows": len(dead_all),
        "late_dead_rows": len(late_dead),
        "p0_active_rows": len(p0_act),
        "p0_active_j32": sum(r["J"] == 32 for r in p0_act),
        "p0_active_j64": sum(r["J"] == 64 for r in p0_act),
        "p4_dead_rows": len(p4_dead),
        "p4_dead_zero_rows": len(p4_dead_zero),
        "p4_dead_fraction_all": round(len(p4_dead) / len(rows), 6),
        "p4_dead_fraction_dead": round(len(p4_dead) / len(dead_all), 6),
        "active_p_ge_6_rows": len(act_ge6),
        "active_m_ceil_eq_tail": m_exact_agree,
        "dead_p_ge_6_rows": len(dead_ge6),
        "p5_dead_rows": len(p5_dead),
        "primary_shared_tables": primary["n_tables"],
        "primary_shared_curves": primary["n_curves"],
        "primary_spearman": primary["spearman"],
        "primary_pearson": primary["pearson"],
        "primary_table_ci95_lo": primary["table_ci95"][0],
        "primary_table_ci95_hi": primary["table_ci95"][1],
        "primary_curve_ci95_lo": primary["curve_ci95"][0],
        "primary_curve_ci95_hi": primary["curve_ci95"][1],
        "within_j32_tables": within_32["n_tables"],
        "within_j32_spearman": within_32["spearman"],
        "within_j32_pearson": within_32["pearson"],
        "within_j32_table_ci95": within_32["table_ci95"],
        "within_j32_curve_ci95": within_32["curve_ci95"],
        "within_j64_tables": within_64["n_tables"],
        "within_j64_spearman": within_64["spearman"],
        "within_j64_pearson": within_64["pearson"],
        "within_j64_table_ci95": within_64["table_ci95"],
        "within_j64_curve_ci95": within_64["curve_ci95"],
        "j_adjusted_pearson": round(pearson(x_adj, y_adj), 6),
        "j_adjusted_spearman": round(spearman(x_adj, y_adj), 6),
        "sec_p0_vs_zA_tables": len(sh_p0a),
        "sec_p0_vs_zA_spearman": round(spearman(x0a, y0a), 6),
        "sec_p0_vs_zA_pearson": round(pearson(x0a, y0a), 6),
        "sec_p0_vs_zA_j32_spearman": round(spearman(
            [sum(p0_by_tbl[t]) / len(p0_by_tbl[t]) for t in sh_p0a_32],
            [sum(zA_by_tbl[t]) / len(zA_by_tbl[t]) for t in sh_p0a_32],
        ), 6),
        "sec_p0_vs_zA_j64_spearman": round(spearman(
            [sum(p0_by_tbl[t]) / len(p0_by_tbl[t]) for t in sh_p0a_64],
            [sum(zA_by_tbl[t]) / len(zA_by_tbl[t]) for t in sh_p0a_64],
        ), 6),
        "sec_zD_vs_zA_tables": len(sh_da),
        "sec_zD_vs_zA_spearman": round(spearman(xda, yda), 6),
        "sec_zD_vs_zA_pearson": round(pearson(xda, yda), 6),
        "sec_p0_icc_pooled": icc_pool["icc"],
        "sec_p0_icc_j32": icc_32["icc"],
        "sec_p0_icc_j64": icc_64["icc"],
        "sec_p0_j64_j32_row_median_ratio": round(median(r64_row) / median(r32_row), 6),
        "sec_p0_j64_j32_tbl_median_ratio": round(median(r64_tbl) / median(r32_tbl), 6),
        "sec_p4_ols_beta": [round(v, 6) for v in beta_p4],
        "sec_p4_ols_r2": round(r2_p4, 6),
        "sec_act_ols_beta": [round(v, 6) for v in beta_act],
        "sec_act_ols_r2": round(r2_act, 6),
        "mech_b2_l4_over_S_spearman": round(spearman(mech_b2_x, mech_b2_y), 6),
        "mech_b2_l4_over_S_pearson": round(pearson(mech_b2_x, mech_b2_y), 6),
        "mech_b2_median_ratio": round(median(mech_b2_rat), 6),
        "mech_b3_raw_spearman": round(spearman(mech_b3_x, mech_b3_y), 6),
        "mech_b3_raw_pearson": round(pearson(mech_b3_x, mech_b3_y), 6),
        "mech_b3_raw_median_ratio": round(median(mech_b3_rat), 6),
        "mech_b3_corr_spearman": round(spearman(mech_b3c_x, mech_b3c_y), 6),
        "mech_b3_corr_pearson": round(pearson(mech_b3c_x, mech_b3c_y), 6),
        "mech_b3_corr_median_ratio": round(median(mech_b3c_rat), 6),
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
