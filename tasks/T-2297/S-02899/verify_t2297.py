#!/usr/bin/env python3
"""Self-contained stdlib verifier for T-2297 (40-salt J8 follow-up to verified T-2289/S-02878).

Verifies exact SHA-256 integrity of baseline S-02878 (20 salts 295..314) and fresh added T-2297
(20 salts 327..346) packs and job manifests on the 200 J8 specs (tables 5040..5239, 8,000 combined runs),
live-replays 28 pure-Python 200k-addition scalar-class G6 checkpoints (8 T-2037 + 8 baseline + 12 fresh),
computes category counts/iid excesses, low-c vs high-c rare-only lock fractions, max rare-locked c,
P6/P7/P8/P9+ channel & outlier structure, 20->40 transitions, cross-cohort correlations, M0/M1/M2 fits,
conditional iid Poisson-binomial tails, 4 bootstrap schemes, and evaluates the pre-registered T-2297 rule.
"""
import base64
import hashlib
import json
import math
import random
import zlib
from collections import Counter
from itertools import product
from pathlib import Path

DEEP_PROD_THR = 32_000_000
J_VAL = 8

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


def median(xs):
    s = sorted(xs)
    n = len(s)
    return s[n // 2] if n % 2 else 0.5 * (s[n // 2 - 1] + s[n // 2])


def ci95(xs):
    s = sorted(x for x in xs if not math.isnan(x))
    n = len(s)
    return [round(s[int(0.025 * (n - 1))], 4), round(s[int(0.975 * (n - 1))], 4)]


def pearson(x, y):
    mx, my = sum(x) / len(x), sum(y) / len(y)
    num = sum((a - mx) * (b - my) for a, b in zip(x, y))
    dx = math.sqrt(sum((a - mx) ** 2 for a in x))
    dy = math.sqrt(sum((b - my) ** 2 for b in y))
    return num / (dx * dy) if dx and dy else 0.0


def ranks(v):
    idx = sorted(range(len(v)), key=lambda i: v[i])
    r = [0.0] * len(v)
    i = 0
    while i < len(v):
        j = i
        while j + 1 < len(v) and v[idx[j + 1]] == v[idx[i]]:
            j += 1
        avg = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            r[idx[k]] = avg
        i = j + 1
    return r


def spearman(x, y):
    return pearson(ranks(x), ranks(y))


def classify_ps(ps):
    if len(ps) == 0:
        return "zero"
    if len(ps) == 1:
        return "singleton"
    cnt = Counter(ps)
    if 6 in cnt and any(p >= 7 for p in cnt):
        return "P6_rare_mixed"
    if 6 in cnt:
        return "pure_P6"
    if len(cnt) == 1:
        return "rare_locked"
    return "rare_mixed"


def fit_m012(groups, pi):
    if not groups:
        return {"lam": 0.0, "lrt1": 0.0, "alpha": 1e6, "lrt2": 0.0, "aic": [0.0, 2.0, 2.0], "daic": 0.0}
    k0 = max(0, len(pi) - 1)
    ll0 = sum(n * math.log(pi[p]) for cnt in groups for p, n in cnt.items())
    locked_terms, n_sw, ll_sw_const = [], 0, 0.0
    for cnt in groups:
        c = sum(cnt.values())
        if len(cnt) == 1:
            p = next(iter(cnt))
            locked_terms.append((pi[p], pi[p] ** c))
        else:
            n_sw += 1
            for p, n in cnt.items():
                ll_sw_const += n * math.log(pi[p])

    def ll1(lam):
        if n_sw > 0 and lam >= 1.0:
            return -1e300
        oml = 1.0 - lam
        tot = ll_sw_const + (n_sw * math.log(oml) if n_sw > 0 else 0.0)
        for pp, ppc in locked_terms:
            tot += math.log(lam * pp + oml * ppc)
        return tot

    phi = (math.sqrt(5) - 1) / 2
    if n_sw == 0:
        bl, bll1 = 1.0, ll1(1.0)
    else:
        bl, bll1 = 0.0, ll0
        for i in range(1, 500):
            g = i / 500.0
            v = ll1(g)
            if v > bll1:
                bll1, bl = v, g
        lo, hi = max(0.0, bl - 0.005), min(1.0 - 1e-12, bl + 0.005)
        for _ in range(45):
            m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
            if ll1(m1) > ll1(m2):
                hi = m2
            else:
                lo = m1
        c0 = 0.5 * (lo + hi)
        if ll1(c0) > bll1:
            bll1, bl = ll1(c0), c0
    lrt1 = max(0.0, 2.0 * (bll1 - ll0))

    def ll2(alpha):
        tot = 0.0
        lg_a = math.lgamma(alpha)
        for cnt in groups:
            c = sum(cnt.values())
            tot += lg_a - math.lgamma(alpha + c)
            for p, n in cnt.items():
                ap = alpha * pi[p]
                tot += math.lgamma(ap + n) - math.lgamma(ap)
        return tot

    ba, bll2 = 1e6, ll0
    for i in range(-200, 601, 2):
        a = 10.0 ** (i / 100.0)
        v = ll2(a)
        if v > bll2:
            bll2, ba = v, a
    lo, hi = max(0.01, ba / 1.15), min(1e6, ba * 1.15)
    for _ in range(45):
        m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
        if ll2(m1) > ll2(m2):
            hi = m2
        else:
            lo = m1
    c0 = 0.5 * (lo + hi)
    if ll2(c0) > bll2:
        bll2, ba = ll2(c0), c0
    lrt2 = max(0.0, 2.0 * (bll2 - ll0))
    aic0 = 2.0 * k0 - 2.0 * ll0
    aic1 = 2.0 * (k0 + 1) - 2.0 * bll1
    aic2 = 2.0 * (k0 + 1) - 2.0 * bll2
    return {
        "lam": bl, "lrt1": lrt1, "alpha": ba, "lrt2": lrt2,
        "aic": [round(aic0, 2), round(aic1, 2), round(aic2, 2)], "daic": aic1 - aic2,
    }


def fast_lam(groups, pi):
    if not groups:
        return 0.0
    locked_terms, n_sw = [], 0
    for cnt in groups:
        c = sum(cnt.values())
        if len(cnt) == 1:
            p = next(iter(cnt))
            locked_terms.append((pi[p], pi[p] ** c))
        else:
            n_sw += 1
    if n_sw == 0:
        return 1.0

    def ll1(lam):
        oml = 1.0 - lam
        tot = n_sw * math.log(oml)
        for pp, ppc in locked_terms:
            tot += math.log(lam * pp + oml * ppc)
        return tot

    bl, bv = 0.0, ll1(0.0)
    for i in range(1, 40):
        g = i / 40.0
        v = ll1(g)
        if v > bv:
            bv, bl = v, g
    lo, hi = max(0.0, bl - 0.03), min(1.0 - 1e-10, bl + 0.03)
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(28):
        m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
        if ll1(m1) > ll1(m2):
            hi = m2
        else:
            lo = m1
    return 0.5 * (lo + hi)


def eval_subset(sp_list, key="ps", fit_full=True):
    all_p = Counter()
    groups = []
    obs = {"pure_P6": 0, "rare_locked": 0, "rare_mixed": 0, "P6_rare_mixed": 0}
    low_rl = low_rm = hi_rl = hi_rm = max_rl_c = 0
    rl_p7_tables = 0
    rl_ge6_tables = 0
    for sp in sp_list:
        ps = sp[key]
        for p in ps:
            all_p[p] += 1
        c = len(ps)
        if c >= 2:
            cnt = Counter(ps)
            groups.append(cnt)
            has6 = 6 in cnt
            has_r = any(p >= 7 for p in cnt)
            if has6 and not has_r:
                obs["pure_P6"] += 1
            elif not has6 and len(cnt) == 1:
                obs["rare_locked"] += 1
                if 7 in cnt:
                    rl_p7_tables += 1
                if c >= 6:
                    rl_ge6_tables += 1
                if c > max_rl_c:
                    max_rl_c = c
                if c <= 4:
                    low_rl += 1
                else:
                    hi_rl += 1
            elif not has6:
                obs["rare_mixed"] += 1
                if c <= 4:
                    low_rm += 1
                else:
                    hi_rm += 1
            else:
                obs["P6_rare_mixed"] += 1
    tot = sum(all_p.values())
    pi = {p: v / tot for p, v in all_p.items()} if tot else {}
    q6 = pi.get(6, 0.0)
    qr = 1.0 - q6
    rps = [p for p in pi if p >= 7]
    exp = {"pure_P6": 0.0, "rare_locked": 0.0, "rare_mixed": 0.0, "P6_rare_mixed": 0.0}
    for cnt in groups:
        c = sum(cnt.values())
        ep6 = q6 ** c
        erl = sum(pi[p] ** c for p in rps)
        ero = qr ** c
        exp["pure_P6"] += ep6
        exp["rare_locked"] += erl
        exp["rare_mixed"] += ero - erl
        exp["P6_rare_mixed"] += 1.0 - ep6 - ero
    low_n = low_rl + low_rm
    hi_n = hi_rl + hi_rm
    low_lk = low_rl / low_n if low_n > 0 else float("nan")
    hi_lk = hi_rl / hi_n if hi_n > 0 else float("nan")
    rn = low_n + hi_n
    rlk = obs["rare_locked"] / rn if rn > 0 else float("nan")
    rl_exc = obs["rare_locked"] - exp["rare_locked"]
    mix_def = exp["P6_rare_mixed"] - obs["P6_rare_mixed"]
    p6_exc = obs["pure_P6"] - exp["pure_P6"]
    # Pre-registered T-2297 verdict rule (closes c=6 gap and requires n_low >= 5 and n_high >= 5)
    adeq = (low_n >= 5 and hi_n >= 5)
    sup = adeq and (hi_lk <= 0.20) and (low_lk >= 0.80) and (max_rl_c <= 5)
    ref = adeq and ((max_rl_c >= 6) or (hi_lk >= 0.60) or (low_lk < 0.60))
    res = {
        "deep": tot, "multi": len(groups), "p_hist": {str(k): all_p[k] for k in sorted(all_p)},
        "obs": obs, "exp": exp, "pi": pi, "groups": groups,
        "low_rl": low_rl, "low_n": low_n, "low_lk": low_lk,
        "hi_rl": hi_rl, "hi_n": hi_n, "hi_lk": hi_lk,
        "max_rl_c": max_rl_c, "rl_p7_tables": rl_p7_tables, "rl_ge6_tables": rl_ge6_tables,
        "rn": rn, "rlk": rlk, "rl_exc": rl_exc, "mix_def": mix_def, "p6_exc": p6_exc,
        "adeq": adeq, "sup": sup, "ref": ref,
    }
    if fit_full:
        res["models"] = fit_m012(groups, pi)
    return res


def poisson_binom_tail(probs, k_obs):
    dp = [1.0]
    for pl in probs:
        ndp = [0.0] * (len(dp) + 1)
        for j, v in enumerate(dp):
            ndp[j] += v * (1.0 - pl)
            ndp[j + 1] += v * pl
        dp = ndp
    return sum(probs), sum(dp[k_obs:])


def unpack_b85(path: Path, expected_sha: str):
    txt = path.read_text().strip()
    assert hashlib.sha256(txt.encode("ascii")).hexdigest() == expected_sha
    raw = zlib.decompress(base64.b85decode(txt))
    assert len(raw) == 4000 * 4
    return [(raw[4 * i] | (raw[4 * i + 1] << 8) | (raw[4 * i + 2] << 16), raw[4 * i + 3]) for i in range(4000)]


def main():
    here = Path(__file__).resolve().parent
    freeze = json.loads((here / "freeze_t2297.json").read_text())
    curves = freeze["curves"]
    base_salts = freeze["baseline_salts"]
    add_salts = freeze["added_salts"]

    # 1. Verify exact SHA-256 of both 4,000-job manifests (baseline T-2289 + added T-2297)
    def build_jobs_sha(salt_dict, s_lo, s_hi):
        lines = []
        jid = 0
        for blk in range(2):
            base = 5040 + 100 * blk
            for ci in range(20):
                rv, lv = curves[str(ci)]
                for k in range(5):
                    tbl = base + 5 * ci + k
                    for s in range(s_lo, s_hi):
                        lines.append(f"{jid}\t{ci}\t8\t{tbl}\t{rv}\t{lv}\t{salt_dict[str(s)]}\n")
                        jid += 1
        assert jid == 4000
        return hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()

    assert build_jobs_sha(base_salts, 295, 315) == freeze["baseline_inputs_sha256"]
    assert build_jobs_sha(add_salts, 327, 347) == freeze["added_inputs_sha256"]

    # 2. Verify SHA-256 and unpack both 4,000-run packs (total 8,000 runs)
    unp_base = unpack_b85(here / "data_pack_2289.b85", freeze["baseline_pack_sha256"])
    unp_add = unpack_b85(here / "data_pack_2297_add.b85", freeze["added_pack_sha256"])

    # 3. Live pure-Python 200k-addition scalar-class G6 replays (8 T-2037 + 8 baseline + 12 fresh added = 28/28)
    t2037_ok = 0
    for ck in freeze["t2037_spot_checkpoints_200k"]:
        rv, lv = curves[str(ck["curve"])]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, 0x5354415254)
        assert gl == ck["lag2_200k"] and ge == ck["esc_200k"]
        t2037_ok += 1

    base_ok = 0
    for ck in freeze["baseline_spot_checkpoints_200k"]:
        rv, lv = curves[str(ck["curve"])]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, int(ck["salt_hex"], 16))
        assert gl == ck["lag2_200k"] and ge == ck["esc_200k"]
        ul16, udet = unp_base[ck["jid"]]
        assert ul16 == ck["lag2_16m"] and udet == ck["detP3"]
        base_ok += 1

    add_ok = 0
    for ck in freeze["added_spot_checkpoints_200k"]:
        rv, lv = curves[str(ck["curve"])]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, int(ck["salt_hex"], 16))
        assert gl == ck["lag2_200k"] and ge == ck["esc_200k"]
        ul16, udet = unp_add[ck["jid"]]
        assert ul16 == ck["lag2_16m"] and udet == ck["detP3"]
        add_ok += 1

    # 4. Build 200 combined 40-salt spec records
    specs = []
    nondeep_max = 0
    deep_min = 10**18
    deep_lt6 = 0
    for si in range(200):
        blk, rem = si // 100, si % 100
        ci, k = rem // 5, rem % 5
        table = 5040 + 100 * blk + 5 * ci + k
        b_runs = unp_base[si * 20 : (si + 1) * 20]
        a_runs = unp_add[si * 20 : (si + 1) * 20]
        ds_all, ds_b, ds_a, ds_30 = [], [], [], []
        for idx40, (l16, det) in enumerate(b_runs + a_runs):
            pr = J_VAL * l16
            if pr > DEEP_PROD_THR:
                if pr < deep_min:
                    deep_min = pr
                if det < 6:
                    deep_lt6 += 1
                ds_all.append((pr, det))
                if idx40 < 20:
                    ds_b.append((pr, det))
                else:
                    ds_a.append((pr, det))
                if idx40 < 30:
                    ds_30.append((pr, det))
            else:
                if pr > nondeep_max:
                    nondeep_max = pr
        specs.append({
            "si": si, "blk": blk, "curve": ci, "k": k, "table": table,
            "ds": ds_all, "ps": [p for _, p in ds_all],
            "ps_b": [p for _, p in ds_b], "ps_a": [p for _, p in ds_a], "ps_30": [p for _, p in ds_30],
        })
    assert deep_lt6 == 0 and deep_min > nondeep_max

    # 5. Evaluate combined 40-salt (pooled + per-block), baseline 20, added 20, and 30-salt prefix
    pooled = eval_subset(specs, key="ps", fit_full=True)
    blk_res = [eval_subset([sp for sp in specs if sp["blk"] == b], key="ps", fit_full=True) for b in range(2)]
    base20 = eval_subset(specs, key="ps_b", fit_full=True)
    add20 = eval_subset(specs, key="ps_a", fit_full=True)
    pref30 = eval_subset(specs, key="ps_30", fit_full=False)

    # 6. 20 -> 40 persistence transitions & cross-cohort correlations
    rl20_gain = rl20_stay = rl20_to_rm = rl20_to_mix = 0
    p620_gain = p620_stay = 0
    for sp in specs:
        c20, c40 = classify_ps(sp["ps_b"]), classify_ps(sp["ps"])
        if len(sp["ps"]) > len(sp["ps_b"]):
            if c20 == "rare_locked":
                rl20_gain += 1
                if c40 == "rare_locked":
                    rl20_stay += 1
                elif c40 == "rare_mixed":
                    rl20_to_rm += 1
                else:
                    rl20_to_mix += 1
            elif c20 == "pure_P6":
                p620_gain += 1
                if c40 == "pure_P6":
                    p620_stay += 1

    b_tot = [len(sp["ps_b"]) for sp in specs]
    a_tot = [len(sp["ps_a"]) for sp in specs]
    b_p6 = [sp["ps_b"].count(6) for sp in specs]
    a_p6 = [sp["ps_a"].count(6) for sp in specs]
    b_p7 = [sp["ps_b"].count(7) for sp in specs]
    a_p7 = [sp["ps_a"].count(7) for sp in specs]

    # 7. P8/P9 channel structure & exact hypergeometric test for P8 inside P6 tables
    p8_tbls = [sp for sp in specs if 8 in sp["ps"]]
    p8_in_mix = sum(1 for sp in p8_tbls if classify_ps(sp["ps"]) == "P6_rare_mixed")
    p6_tbl_n = sum(1 for sp in specs if 6 in sp["ps"])
    p8_hyp_p = math.comb(p6_tbl_n, len(p8_tbls)) / math.comb(200, len(p8_tbls))
    rm_p7p9 = sum(1 for sp in specs if classify_ps(sp["ps"]) == "rare_mixed" and set(sp["ps"]) == {7, 9})

    # 8. Conditional iid Poisson-binomial tails for all 36 rare-only & 12 high-c rare-only
    all_rare = Counter(p for sp in specs for p in sp["ps"] if p >= 7)
    tot_r = sum(all_rare.values())
    q_r = {p: c / tot_r for p, c in all_rare.items()}
    ro_all = [sp for sp in specs if classify_ps(sp["ps"]) in ("rare_locked", "rare_mixed")]
    ro_hi = [sp for sp in ro_all if len(sp["ps"]) >= 5]
    e_all, p_all = poisson_binom_tail([sum(q ** len(s["ps"]) for q in q_r.values()) for s in ro_all], pooled["obs"]["rare_locked"])
    e_hi, p_hi = poisson_binom_tail([sum(q ** len(s["ps"]) for q in q_r.values()) for s in ro_hi], pooled["hi_rl"])

    # Prod range locked vs switched
    lk_rng, sw_rng = [], []
    for sp in specs:
        if len(sp["ds"]) >= 2:
            prods = [pr for pr, _ in sp["ds"]]
            rf = (max(prods) - min(prods)) / max(prods)
            if len(set(sp["ps"])) == 1:
                lk_rng.append(rf)
            else:
                sw_rng.append(rf)

    # 9. Four bootstrap schemes (B=2000 curve, table, stratified block-table; exact 2^2=4 block)
    by_curve = [[sp for sp in specs if sp["curve"] == ci] for ci in range(20)]
    by_block = [[sp for sp in specs if sp["blk"] == b] for b in range(2)]
    rng = random.Random(freeze["bootstrap_seed"])
    B = freeze["bootstrap_B"]

    def boot_summary(samples):
        return {
            "p_ref": round(sum(1 for s in samples if s["ref"]) / len(samples), 4),
            "p_sup": round(sum(1 for s in samples if s["sup"]) / len(samples), 4),
            "p_adeq": round(sum(1 for s in samples if s["adeq"]) / len(samples), 4),
            "low_lk": ci95([s["low_lk"] for s in samples]),
            "hi_n": ci95([s["hi_n"] for s in samples]),
            "hi_lk": ci95([s["hi_lk"] for s in samples]),
            "max_c": ci95([s["max_rl_c"] for s in samples]),
            "rl_exc": ci95([s["rl_exc"] for s in samples]),
            "lam": ci95([s["lam"] for s in samples]),
        }

    def run_samps(gen, n_rep):
        out_s = []
        for _ in range(n_rep):
            ms = eval_subset(gen(), key="ps", fit_full=False)
            ms["lam"] = fast_lam(ms["groups"], ms["pi"])
            out_s.append(ms)
        return boot_summary(out_s)

    boot_curve = run_samps(lambda: [sp for ci in (rng.randrange(20) for _ in range(20)) for sp in by_curve[ci]], B)
    boot_table = run_samps(lambda: [specs[rng.randrange(200)] for _ in range(200)], B)
    boot_strat = run_samps(
        lambda: [by_block[0][rng.randrange(100)] for _ in range(100)] + [by_block[1][rng.randrange(100)] for _ in range(100)],
        B,
    )
    blk_exact_samps = []
    for combo in product((0, 1), repeat=2):
        samp = by_block[combo[0]] + by_block[combo[1]]
        ms = eval_subset(samp, key="ps", fit_full=False)
        ms["lam"] = fast_lam(ms["groups"], ms["pi"])
        blk_exact_samps.append(ms)
    boot_blk_exact = {
        "p_ref": round(sum(1 for s in blk_exact_samps if s["ref"]) / 4, 4),
        "p_sup": round(sum(1 for s in blk_exact_samps if s["sup"]) / 4, 4),
        "p_adeq": round(sum(1 for s in blk_exact_samps if s["adeq"]) / 4, 4),
    }

    # 10. Evaluate pre-registered T-2297 verdict
    conditions = {
        "low_c_n_ge5": pooled["low_n"] >= 5,
        "high_c_n_ge5": pooled["hi_n"] >= 5,
        "high_c_lock_le20": pooled["hi_lk"] <= 0.20,
        "low_c_lock_ge80": pooled["low_lk"] >= 0.80,
        "max_rare_locked_c_le5": pooled["max_rl_c"] <= 5,
    }
    refute_triggers = {
        "any_rare_locked_c_ge6": pooled["max_rl_c"] >= 6,
        "high_c_lock_ge60": pooled["hi_lk"] >= 0.60,
        "low_c_lock_lt60": pooled["low_lk"] < 0.60,
    }
    verdict = "supports" if pooled["sup"] else ("refutes" if pooled["ref"] else "inconclusive")

    out = {
        "task": "T-2297",
        "verdict": verdict,
        "n_specs": 200,
        "n_salts": 40,
        "combined_runs": 8000,
        "live_200k_checks": f"{t2037_ok + base_ok + add_ok}/28",
        "deep_rows": pooled["deep"],
        "multi_tables": pooled["multi"],
        "obs_40s": pooled["obs"],
        "rare_only_n": pooled["rn"],
        "rare_lock_all": round(pooled["rlk"], 4),
        "low_c_rare_only": f"{pooled['low_rl']}/{pooled['low_n']}",
        "low_c_lock_frac": round(pooled["low_lk"], 4),
        "high_c_rare_only": f"{pooled['hi_rl']}/{pooled['hi_n']}",
        "high_c_lock_frac": round(pooled["hi_lk"], 4),
        "max_rare_locked_c": pooled["max_rl_c"],
        "rare_locked_c_ge6_tables": pooled["rl_ge6_tables"],
        "rare_locked_p7_share": f"{pooled['rl_p7_tables']}/{pooled['obs']['rare_locked']}",
        "rare_locked_excess": round(pooled["rl_exc"], 4),
        "mixed_deficit": round(pooled["mix_def"], 4),
        "pure_P6_excess": round(pooled["p6_exc"], 4),
        "M1_lam_40s": round(pooled["models"]["lam"], 4),
        "M1_lrt_40s": round(pooled["models"]["lrt1"], 3),
        "M2_alpha_40s": round(pooled["models"]["alpha"], 4),
        "M2_lrt_40s": round(pooled["models"]["lrt2"], 3),
        "dAIC_M1_M2_40s": round(pooled["models"]["daic"], 3),
        "validation": {
            "t2037_full": "708/708",
            "live_200k": [f"{t2037_ok}/8", f"{base_ok}/8", f"{add_ok}/12"],
            "nondeep_max_prod": nondeep_max,
            "deep_min_prod": deep_min,
            "deep_detp_lt6": deep_lt6,
        },
        "audit_priors": {
            "N03458_exp_hi_c": 8.9,
            "N03458_P_hi_ge5": 0.94,
            "N03463_exp_hi_c": 13.4,
            "obs_hi_c": pooled["hi_n"],
        },
        "pooled_40s": {
            "p_hist": pooled["p_hist"],
            "exp_iid": {k: round(v, 4) for k, v in pooled["exp"].items()},
            "AIC": pooled["models"]["aic"],
            "cond_iid_all": [round(e_all, 3), float(f"{p_all:.4e}")],
            "cond_iid_high_c": [round(e_hi, 3), float(f"{p_hi:.4e}")],
            "prod_range_med": [round(median(lk_rng), 5), round(median(sw_rng), 5)],
            "p8_in_P6_mixed": f"{p8_in_mix}/{len(p8_tbls)}",
            "p8_hyp_p": float(f"{p8_hyp_p:.4e}"),
            "rm_p7p9_share": f"{rm_p7p9}/{pooled['obs']['rare_mixed']}",
        },
        "cohorts": {
            "base20": {
                "deep": base20["deep"], "multi": base20["multi"],
                "low": f"{base20['low_rl']}/{base20['low_n']}", "hi": f"{base20['hi_rl']}/{base20['hi_n']}",
                "max_c": base20["max_rl_c"], "lam": round(base20["models"]["lam"], 4),
                "dAIC": round(base20["models"]["daic"], 3),
            },
            "add20": {
                "deep": add20["deep"], "multi": add20["multi"],
                "obs": [add20["obs"]["pure_P6"], add20["obs"]["rare_locked"],
                        add20["obs"]["rare_mixed"], add20["obs"]["P6_rare_mixed"]],
                "low": f"{add20['low_rl']}/{add20['low_n']}", "hi": f"{add20['hi_rl']}/{add20['hi_n']}",
                "max_c": add20["max_rl_c"], "lam": round(add20["models"]["lam"], 4),
                "alpha": round(add20["models"]["alpha"], 4), "dAIC": round(add20["models"]["daic"], 3),
            },
            "pref30": {
                "deep": pref30["deep"], "low": f"{pref30['low_rl']}/{pref30['low_n']}",
                "hi": f"{pref30['hi_rl']}/{pref30['hi_n']}", "max_c": pref30["max_rl_c"],
            },
        },
        "transitions_20_to_40": {
            "rl_stay": f"{rl20_stay}/{rl20_gain}",
            "rl_to_rm": rl20_to_rm,
            "rl_to_P6mix": rl20_to_mix,
            "pureP6_stay": f"{p620_stay}/{p620_gain}",
            "corr_tot": [round(pearson(b_tot, a_tot), 4), round(spearman(b_tot, a_tot), 4)],
            "corr_P6": [round(pearson(b_p6, a_p6), 4), round(spearman(b_p6, a_p6), 4)],
            "corr_P7": [round(pearson(b_p7, a_p7), 4), round(spearman(b_p7, a_p7), 4)],
        },
        "per_block": {
            str(b): {
                "deep": blk_res[b]["deep"], "multi": blk_res[b]["multi"],
                "obs": [blk_res[b]["obs"]["pure_P6"], blk_res[b]["obs"]["rare_locked"],
                        blk_res[b]["obs"]["rare_mixed"], blk_res[b]["obs"]["P6_rare_mixed"]],
                "exp": [round(blk_res[b]["exp"]["pure_P6"], 3), round(blk_res[b]["exp"]["rare_locked"], 3),
                        round(blk_res[b]["exp"]["rare_mixed"], 3), round(blk_res[b]["exp"]["P6_rare_mixed"], 3)],
                "low_c": f"{blk_res[b]['low_rl']}/{blk_res[b]['low_n']}",
                "high_c": f"{blk_res[b]['hi_rl']}/{blk_res[b]['hi_n']}",
                "max_rl_c": blk_res[b]["max_rl_c"],
                "M1_lam": round(blk_res[b]["models"]["lam"], 4),
                "M1_lrt": round(blk_res[b]["models"]["lrt1"], 3),
                "M2_alpha": round(blk_res[b]["models"]["alpha"], 3),
                "M2_lrt": round(blk_res[b]["models"]["lrt2"], 3),
                "AIC": blk_res[b]["models"]["aic"],
                "dAIC": round(blk_res[b]["models"]["daic"], 3),
            }
            for b in range(2)
        },
        "bootstrap": {
            "curve_2000": boot_curve,
            "table_2000": boot_table,
            "strat_block_table_2000": boot_strat,
            "block_exact_4": boot_blk_exact,
        },
        "conditions": conditions,
        "refute_triggers": refute_triggers,
        "scope": "scalar-class G6 only; no wall-clock/o(sqrt(r)) claim",
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
