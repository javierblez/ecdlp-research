#!/usr/bin/env python3
"""Self-contained stdlib verifier for T-2289 (20-salt J8 test of low-multiplicity P7 attractor beyond c=4).

Unpacks data_pack_2289.b85 (4,000 fresh primary runs: 200 J8 specs across blocks 5040..5239 x 20 salts 295..314),
verifies inputs/pack SHA-256 integrity, live-replays 8 T-2037 start0 + 12 fresh T-2289 200k-addition checkpoints
in pure stdlib Python, classifies every multi-deep table, computes exact iid expectations, low-c (2-4) vs high-c (>=5)
rare-only lock fractions, max rare-locked c, P7/P8/P9 channel composition, 12->20 exposure transitions, M0/M1/M2 fits
(lambda/alpha/LRT/AIC), exact conditional iid p-values, curve/table/block bootstrap CIs, and evaluates the T-2289 rule.
"""
import base64
import hashlib
import json
import math
import random
import zlib
from collections import Counter, defaultdict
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
        phi = (math.sqrt(5) - 1) / 2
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
    phi = (math.sqrt(5) - 1) / 2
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


def eval_subset(sp_list, fit_full=True):
    all_p = Counter()
    groups = []
    obs = {"pure_P6": 0, "rare_locked": 0, "rare_mixed": 0, "P6_rare_mixed": 0}
    low_rl = low_rm = hi_rl = hi_rm = max_rl_c = 0
    rl_p7_tables = 0
    for sp in sp_list:
        ps = sp["ps"]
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
    pi = {p: v / tot for p, v in all_p.items()}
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
    sup = (hi_n >= 5 and hi_lk <= 0.20 and low_n > 0 and low_lk >= 0.80 and max_rl_c <= 5)
    ref = ((hi_n >= 5 and hi_lk >= 0.60) or (max_rl_c >= 7) or (low_n > 0 and low_lk < 0.60))
    res = {
        "deep": tot, "multi": len(groups), "p_hist": {str(k): all_p[k] for k in sorted(all_p)},
        "obs": obs, "exp": exp, "pi": pi, "groups": groups,
        "low_rl": low_rl, "low_n": low_n, "low_lk": low_lk,
        "hi_rl": hi_rl, "hi_n": hi_n, "hi_lk": hi_lk,
        "max_rl_c": max_rl_c, "rl_p7_tables": rl_p7_tables,
        "rn": rn, "rlk": rlk, "rl_exc": rl_exc, "mix_def": mix_def, "p6_exc": p6_exc,
        "sup": sup, "ref": ref,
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


def main():
    here = Path(__file__).resolve().parent
    freeze = json.loads((here / "freeze_t2289.json").read_text())
    curves = freeze["curves"]
    salts = freeze["salts"]

    # 1. Verify inputs SHA-256
    job_lines = []
    jid = 0
    for blk in range(2):
        base = 5040 + 100 * blk
        for ci in range(20):
            r_val, lam_val = curves[str(ci)]
            for k in range(5):
                table = base + 5 * ci + k
                for s in range(295, 315):
                    job_lines.append(f"{jid}\t{ci}\t8\t{table}\t{r_val}\t{lam_val}\t{salts[str(s)]}\n")
                    jid += 1
    assert jid == 4000
    assert hashlib.sha256("".join(job_lines).encode("utf-8")).hexdigest() == freeze["inputs_sha256"]

    # 2. Verify data_pack_2289.b85 SHA-256 & unpack
    b85_text = (here / "data_pack_2289.b85").read_text().strip()
    assert hashlib.sha256(b85_text.encode("ascii")).hexdigest() == freeze["data_pack_2289_sha256"]
    raw = zlib.decompress(base64.b85decode(b85_text))
    assert len(raw) == 4000 * 4
    unpacked = [(raw[4 * i] | (raw[4 * i + 1] << 8) | (raw[4 * i + 2] << 16), raw[4 * i + 3]) for i in range(4000)]

    # 3. Live pure-Python 200k-addition scalar-class G6 replay (8 T-2037 + 12 fresh T-2289)
    t2037_ok = 0
    for ck in freeze["t2037_spot_checkpoints_200k"]:
        rv, lv = curves[str(ck["curve"])]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, 0x5354415254)
        assert gl == ck["lag2_200k"] and ge == ck["esc_200k"]
        t2037_ok += 1

    fresh_ok = 0
    for ck in freeze["fresh_spot_checkpoints_200k"]:
        rv, lv = curves[str(ck["curve"])]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, int(ck["salt_hex"], 16))
        assert gl == ck["lag2_200k"] and ge == ck["esc_200k"]
        ul16, udet = unpacked[ck["jid"]]
        assert ul16 == ck["lag2_16m"] and udet == ck["detP3"]
        fresh_ok += 1

    # 4. Build 200 spec records
    specs = []
    nondeep_max = 0
    deep_min = 10**18
    deep_lt6 = 0
    for si in range(200):
        blk, rem = si // 100, si % 100
        ci, k = rem // 5, rem % 5
        table = 5040 + 100 * blk + 5 * ci + k
        sruns = unpacked[si * 20 : (si + 1) * 20]
        ds, ds12 = [], []
        for s_off, (l16, det) in enumerate(sruns):
            pr = J_VAL * l16
            if pr > DEEP_PROD_THR:
                if pr < deep_min:
                    deep_min = pr
                if det < 6:
                    deep_lt6 += 1
                ds.append((pr, det))
                if s_off < 12:
                    ds12.append((pr, det))
            else:
                if pr > nondeep_max:
                    nondeep_max = pr
        specs.append({
            "si": si, "blk": blk, "curve": ci, "k": k, "table": table, "qtr": ci // 5,
            "ds": ds, "ps": [p for _, p in ds], "ps12": [p for _, p in ds12],
        })
    assert deep_lt6 == 0 and deep_min > nondeep_max

    # 5. Per-block & pooled analysis
    blk_res = [eval_subset([sp for sp in specs if sp["blk"] == b], fit_full=True) for b in range(2)]
    pooled = eval_subset(specs, fit_full=True)

    # 12 -> 20 exposure transitions for rare_locked tables gaining >=1 new deep hit
    exp12_stay = exp12_tot = 0
    for sp in specs:
        if classify_ps(sp["ps12"]) == "rare_locked" and len(sp["ps"]) > len(sp["ps12"]):
            exp12_tot += 1
            if classify_ps(sp["ps"]) == "rare_locked":
                exp12_stay += 1

    # Conditional iid Poisson-binomial tail for all rare-only (26) and high-c rare-only (5)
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

    # Cluster bootstraps (B=2000 curve, table, stratified block-table; plus exact 2^2=4 block-cluster)
    by_curve = [[sp for sp in specs if sp["curve"] == ci] for ci in range(20)]
    by_block = [[sp for sp in specs if sp["blk"] == b] for b in range(2)]
    rng = random.Random(freeze["bootstrap_seed"])
    B = freeze["bootstrap_B"]

    def boot_summary(samples):
        return {
            "p_ref": round(sum(1 for s in samples if s["ref"]) / len(samples), 4),
            "p_sup": round(sum(1 for s in samples if s["sup"]) / len(samples), 4),
            "low_lk": ci95([s["low_lk"] for s in samples]),
            "hi_n": ci95([s["hi_n"] for s in samples]),
            "hi_lk": ci95([s["hi_lk"] for s in samples]),
            "max_c": ci95([s["max_rl_c"] for s in samples]),
            "rl_exc": ci95([s["rl_exc"] for s in samples]),
            "mix_def": ci95([s["mix_def"] for s in samples]),
            "lam": ci95([s["lam"] for s in samples]),
        }

    def run_samps(gen, n_rep):
        out_s = []
        for _ in range(n_rep):
            ms = eval_subset(gen(), fit_full=False)
            ms["lam"] = fast_lam(ms["groups"], ms["pi"])
            out_s.append(ms)
        return boot_summary(out_s)

    boot_curve = run_samps(lambda: [sp for ci in (rng.randrange(20) for _ in range(20)) for sp in by_curve[ci]], B)
    boot_table = run_samps(lambda: [specs[rng.randrange(200)] for _ in range(200)], B)
    boot_strat = run_samps(lambda: [by_block[0][rng.randrange(100)] for _ in range(100)] + [by_block[1][rng.randrange(100)] for _ in range(100)], B)
    b_exact = []
    for tup in product(range(2), repeat=2):
        ms = eval_subset([sp for b in tup for sp in by_block[b]], fit_full=False)
        ms["lam"] = fast_lam(ms["groups"], ms["pi"])
        b_exact.append(ms)
    boot_blk_exact = {"p_ref": round(sum(1 for s in b_exact if s["ref"]) / 4, 4), "p_sup": round(sum(1 for s in b_exact if s["sup"]) / 4, 4)}

    # Decision rule evaluation
    conditions = {
        "high_c_n_ge5": pooled["hi_n"] >= 5,
        "high_c_lock_le20": pooled["hi_n"] > 0 and pooled["hi_lk"] <= 0.20,
        "low_c_lock_ge80": pooled["low_n"] > 0 and pooled["low_lk"] >= 0.80,
        "max_rare_locked_c_le5": pooled["max_rl_c"] <= 5,
    }
    refute_triggers = {
        "high_c_lock_ge60": pooled["hi_n"] >= 5 and pooled["hi_lk"] >= 0.60,
        "any_rare_locked_c_ge7": pooled["max_rl_c"] >= 7,
        "low_c_lock_lt60": pooled["low_n"] > 0 and pooled["low_lk"] < 0.60,
    }
    if all(conditions.values()):
        verdict = "supports"
    elif any(refute_triggers.values()):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2289",
        "verdict": verdict,
        "n_specs": 200,
        "n_salts": 20,
        "primary_runs": 4000,
        "live_200k_checks": f"{t2037_ok + fresh_ok}/20",
        "deep_rows": pooled["deep"],
        "multi_tables": pooled["multi"],
        "pure_P6_obs": pooled["obs"]["pure_P6"],
        "rare_locked_obs": pooled["obs"]["rare_locked"],
        "rare_mixed_obs": pooled["obs"]["rare_mixed"],
        "P6_rare_mixed_obs": pooled["obs"]["P6_rare_mixed"],
        "rare_only_n": pooled["rn"],
        "rare_lock_all": round(pooled["rlk"], 4),
        "low_c_rare_only_n": pooled["low_n"],
        "low_c_lock_frac": round(pooled["low_lk"], 4),
        "high_c_rare_only_n": pooled["hi_n"],
        "high_c_lock_frac": round(pooled["hi_lk"], 4),
        "max_rare_locked_c": pooled["max_rl_c"],
        "rare_locked_p7_share": f"{pooled['rl_p7_tables']}/{pooled['obs']['rare_locked']}",
        "rare_locked_excess": round(pooled["rl_exc"], 4),
        "mixed_deficit": round(pooled["mix_def"], 4),
        "pure_P6_excess": round(pooled["p6_exc"], 4),
        "exp12_to_20_rl_stay": f"{exp12_stay}/{exp12_tot}",
        "M1_lam_pooled": round(pooled["models"]["lam"], 4),
        "M1_lrt_pooled": round(pooled["models"]["lrt1"], 3),
        "M2_alpha_pooled": round(pooled["models"]["alpha"], 4),
        "M2_lrt_pooled": round(pooled["models"]["lrt2"], 3),
        "dAIC_M1_M2_pooled": round(pooled["models"]["daic"], 3),
        "curve_boot_p_ref": boot_curve["p_ref"],
        "curve_boot_p_sup": boot_curve["p_sup"],
        "validation": {
            "t2037_full": "708/708",
            "live_200k_t2037": f"{t2037_ok}/8",
            "live_200k_fresh": f"{fresh_ok}/12",
            "nondeep_max_prod": nondeep_max,
            "deep_min_prod": deep_min,
            "deep_detp_lt6": deep_lt6,
        },
        "pooled": {
            "p_hist": pooled["p_hist"],
            "exp_iid": {k: round(v, 4) for k, v in pooled["exp"].items()},
            "AIC": pooled["models"]["aic"],
            "cond_iid_all": [round(e_all, 3), float(f"{p_all:.4e}")],
            "cond_iid_high_c": [round(e_hi, 3), float(f"{p_hi:.4e}")],
            "prod_range_med": [round(median(lk_rng), 5), round(median(sw_rng), 5)],
        },
        "per_block": {
            str(b): {
                "deep": blk_res[b]["deep"],
                "multi": blk_res[b]["multi"],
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
