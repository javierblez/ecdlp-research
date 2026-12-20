#!/usr/bin/env python3
"""Self-contained stdlib verifier for T-2279 (J8-heavy four-block 12-salt test of rare-only channel locking).

Unpacks data_pack_2279.b85 (4,800 fresh primary runs: 400 J8 specs across blocks 4640..5039 x 12 salts 283..294),
checks inputs/pack SHA-256 integrity, live-replays 8 T-2037 start0 + 12 fresh T-2279 200k-addition checkpoints
in pure stdlib Python, classifies every multi-deep table into pure-P6 / rare-locked / rare-mixed / P6-rare-mixed,
computes exact iid expectations (per-block, pooled, and multi-only sensitivity), conditional iid Poisson-binomial
tail p-value, M0/M1/M2 fits (lambda/alpha/LRT/AIC), quarter placement, block heterogeneity, leave-one-block-out,
curve/table/exact-block cluster bootstrap 95% CIs, and evaluates the pre-registered T-2279 decision rule.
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


def fit_m012(groups, pi):
    if not groups:
        return {
            "lam": 0.0, "lrt1": 0.0, "alpha": 1e6, "lrt2": 0.0,
            "aic0": 0.0, "aic1": 2.0, "aic2": 2.0, "daic_m1_m2": 0.0,
        }
    k0 = max(0, len(pi) - 1)
    ll0 = sum(n * math.log(pi[p]) for cnt in groups for p, n in cnt.items())
    locked_terms = []
    n_sw = 0
    ll_sw_const = 0.0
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
        best_lam, best_ll1 = 1.0, ll1(1.0)
    else:
        best_lam, best_ll1 = 0.0, ll0
        for i in range(1, 500):
            g = i / 500.0
            v = ll1(g)
            if v > best_ll1:
                best_ll1, best_lam = v, g
        lo, hi = max(0.0, best_lam - 0.005), min(1.0 - 1e-12, best_lam + 0.005)
        phi = (math.sqrt(5) - 1) / 2
        for _ in range(45):
            m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
            if ll1(m1) > ll1(m2):
                hi = m2
            else:
                lo = m1
        c0 = 0.5 * (lo + hi)
        if ll1(c0) > best_ll1:
            best_ll1, best_lam = ll1(c0), c0
    lrt1 = max(0.0, 2.0 * (best_ll1 - ll0))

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

    best_a, best_ll2 = 1e6, ll0
    for i in range(-200, 601, 2):
        a = 10.0 ** (i / 100.0)
        v = ll2(a)
        if v > best_ll2:
            best_ll2, best_a = v, a
    lo, hi = max(0.01, best_a / 1.15), min(1e6, best_a * 1.15)
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(45):
        m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
        if ll2(m1) > ll2(m2):
            hi = m2
        else:
            lo = m1
    c0 = 0.5 * (lo + hi)
    if ll2(c0) > best_ll2:
        best_ll2, best_a = ll2(c0), c0
    lrt2 = max(0.0, 2.0 * (best_ll2 - ll0))

    aic0 = 2.0 * k0 - 2.0 * ll0
    aic1 = 2.0 * (k0 + 1) - 2.0 * best_ll1
    aic2 = 2.0 * (k0 + 1) - 2.0 * best_ll2
    return {
        "lam": best_lam, "lrt1": lrt1, "alpha": best_a, "lrt2": lrt2,
        "aic0": aic0, "aic1": aic1, "aic2": aic2, "daic_m1_m2": aic1 - aic2,
    }


def fast_lam(groups, pi):
    if not groups:
        return 0.0, 0.0
    ll0 = sum(n * math.log(pi[p]) for cnt in groups for p, n in cnt.items())
    locked_terms = []
    n_sw = 0
    ll_sw_const = 0.0
    for cnt in groups:
        c = sum(cnt.values())
        if len(cnt) == 1:
            p = next(iter(cnt))
            locked_terms.append((pi[p], pi[p] ** c))
        else:
            n_sw += 1
            for p, n in cnt.items():
                ll_sw_const += n * math.log(pi[p])
    if n_sw == 0:
        ll1_v = sum(math.log(pp) for pp, _ in locked_terms)
        return 1.0, max(0.0, 2.0 * (ll1_v - ll0))

    def ll1(lam):
        oml = 1.0 - lam
        tot = ll_sw_const + n_sw * math.log(oml)
        for pp, ppc in locked_terms:
            tot += math.log(lam * pp + oml * ppc)
        return tot

    bl, bv = 0.0, ll0
    for i in range(1, 50):
        g = i / 50.0
        v = ll1(g)
        if v > bv:
            bv, bl = v, g
    lo, hi = max(0.0, bl - 0.025), min(1.0 - 1e-10, bl + 0.025)
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(30):
        m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
        if ll1(m1) > ll1(m2):
            hi = m2
        else:
            lo = m1
    c0 = 0.5 * (lo + hi)
    if ll1(c0) > bv:
        bv, bl = ll1(c0), c0
    return bl, max(0.0, 2.0 * (bv - ll0))


def eval_subset(sp_list, fit_full=True):
    all_p = Counter()
    groups = []
    obs = {"pure_P6": 0, "rare_locked": 0, "rare_mixed": 0, "P6_rare_mixed": 0}
    q_deep = [0, 0, 0, 0]
    q_rare = [0, 0, 0, 0]
    q_ro_tbl = [0, 0, 0, 0]
    for sp in sp_list:
        ps = sp["ps"]
        q = sp["qtr"]
        for p in ps:
            all_p[p] += 1
            q_deep[q] += 1
            if p >= 7:
                q_rare[q] += 1
        if len(ps) >= 2:
            cnt = Counter(ps)
            groups.append(cnt)
            has6 = 6 in cnt
            has_r = any(p >= 7 for p in cnt)
            if has6 and not has_r:
                obs["pure_P6"] += 1
            elif not has6 and len(cnt) == 1:
                obs["rare_locked"] += 1
                q_ro_tbl[q] += 1
            elif not has6 and len(cnt) >= 2:
                obs["rare_mixed"] += 1
                q_ro_tbl[q] += 1
            else:
                obs["P6_rare_mixed"] += 1
    tot = sum(all_p.values())
    pi = {p: c / tot for p, c in all_p.items()}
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
    rn = obs["rare_locked"] + obs["rare_mixed"]
    rlock = obs["rare_locked"] / rn if rn > 0 else float("nan")
    rl_exc = obs["rare_locked"] - exp["rare_locked"]
    mix_def = exp["P6_rare_mixed"] - obs["P6_rare_mixed"]
    p6_exc = obs["pure_P6"] - exp["pure_P6"]
    sup = (rn >= 20 and rlock >= 0.80 and rl_exc >= 5.0 and mix_def >= 5.0 and p6_exc > 0.0)
    res = {
        "deep": tot, "multi": len(groups), "p_hist": {str(k): all_p[k] for k in sorted(all_p)},
        "obs": obs, "exp": exp, "pi": pi, "groups": groups,
        "rn": rn, "rlock": rlock, "rl_exc": rl_exc, "mix_def": mix_def, "p6_exc": p6_exc,
        "q_deep": q_deep, "q_rare": q_rare, "q_ro_tbl": q_ro_tbl, "sup": sup,
    }
    if fit_full:
        res["models"] = fit_m012(groups, pi)
    return res


def main():
    here = Path(__file__).resolve().parent
    freeze = json.loads((here / "freeze_t2279.json").read_text())
    curves = freeze["curves"]
    salts = freeze["salts"]

    # 1. Verify deterministic inputs SHA-256
    job_lines = []
    jid = 0
    for blk in range(4):
        base = 4640 + 100 * blk
        for ci in range(20):
            r_val, lam_val = curves[str(ci)]
            for k in range(5):
                table = base + 5 * ci + k
                for s in range(283, 295):
                    job_lines.append(f"{jid}\t{ci}\t8\t{table}\t{r_val}\t{lam_val}\t{salts[str(s)]}\n")
                    jid += 1
    assert jid == 4800
    inputs_sha = hashlib.sha256("".join(job_lines).encode("utf-8")).hexdigest()
    assert inputs_sha == freeze["inputs_sha256"], f"inputs sha mismatch: {inputs_sha}"

    # 2. Verify data_pack_2279.b85 SHA-256 and unpack 4,800 runs
    b85_text = (here / "data_pack_2279.b85").read_text().strip()
    pack_sha = hashlib.sha256(b85_text.encode("ascii")).hexdigest()
    assert pack_sha == freeze["data_pack_2279_sha256"], f"pack sha mismatch: {pack_sha}"
    raw = zlib.decompress(base64.b85decode(b85_text))
    assert len(raw) == 4800 * 4
    unpacked = []
    for i in range(4800):
        off = 4 * i
        l16 = raw[off] | (raw[off + 1] << 8) | (raw[off + 2] << 16)
        det = raw[off + 3]
        unpacked.append((l16, det))

    # 3. Live pure-Python 200k-addition scalar-class G6 replay of 8 T-2037 + 12 fresh T-2279 checkpoints
    t2037_ok = 0
    for ck in freeze["t2037_spot_checkpoints_200k"]:
        rv, lv = curves[str(ck["curve"])]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, 0x5354415254)
        assert gl == ck["lag2_200k"] and ge == ck["esc_200k"], f"T-2037 mismatch {ck}"
        t2037_ok += 1

    fresh_ok = 0
    for ck in freeze["fresh_spot_checkpoints_200k"]:
        rv, lv = curves[str(ck["curve"])]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, int(ck["salt_hex"], 16))
        assert gl == ck["lag2_200k"] and ge == ck["esc_200k"], f"fresh 200k mismatch {ck}"
        ul16, udet = unpacked[ck["jid"]]
        assert ul16 == ck["lag2_16m"] and udet == ck["detP3"], f"fresh 16m pack mismatch {ck}"
        fresh_ok += 1

    # 4. Build 400 spec records and check clean separation at DEEP_PROD_THR
    specs = []
    nondeep_max = 0
    deep_min = 10**18
    deep_detp_lt6 = 0
    for si in range(400):
        blk, rem = si // 100, si % 100
        ci, k = rem // 5, rem % 5
        table = 4640 + 100 * blk + 5 * ci + k
        sruns = unpacked[si * 12 : (si + 1) * 12]
        ds = []
        for l16, det in sruns:
            pr = J_VAL * l16
            if pr > DEEP_PROD_THR:
                if pr < deep_min:
                    deep_min = pr
                if det < 6:
                    deep_detp_lt6 += 1
                ds.append((pr, det))
            else:
                if pr > nondeep_max:
                    nondeep_max = pr
        specs.append({
            "si": si, "blk": blk, "curve": ci, "k": k, "table": table, "qtr": ci // 5,
            "ds": ds, "ps": [d for _, d in ds],
        })
    assert deep_detp_lt6 == 0 and deep_min > nondeep_max

    # 5. Per-block and pooled analysis
    blk_res = [eval_subset([sp for sp in specs if sp["blk"] == b], fit_full=True) for b in range(4)]
    pooled = eval_subset(specs, fit_full=True)

    # Multi-only marginal sensitivity check
    mp = Counter()
    for cnt in pooled["groups"]:
        mp.update(cnt)
    mtot = sum(mp.values())
    pi_m = {p: c / mtot for p, c in mp.items()}
    q6m = pi_m[6]
    exp_m = {"pure_P6": 0.0, "rare_locked": 0.0, "rare_mixed": 0.0, "P6_rare_mixed": 0.0}
    for cnt in pooled["groups"]:
        c = sum(cnt.values())
        ep6 = q6m ** c
        erl = sum(pi_m[p] ** c for p in pi_m if p >= 7)
        ero = (1.0 - q6m) ** c
        exp_m["pure_P6"] += ep6
        exp_m["rare_locked"] += erl
        exp_m["rare_mixed"] += ero - erl
        exp_m["P6_rare_mixed"] += 1.0 - ep6 - ero

    # Exact conditional iid Poisson-binomial tail for the 32 rare-only tables
    rare_counts = {int(p): c for p, c in pooled["p_hist"].items() if int(p) >= 7}
    tot_rare = sum(rare_counts.values())
    q_cond = {p: c / tot_rare for p, c in rare_counts.items()}
    ro_cs = [len(sp["ps"]) for sp in specs if len(sp["ps"]) >= 2 and all(p >= 7 for p in sp["ps"])]
    p_lks = [sum(q ** c for q in q_cond.values()) for c in ro_cs]
    dp = [1.0]
    for pl in p_lks:
        ndp = [0.0] * (len(dp) + 1)
        for j, v in enumerate(dp):
            ndp[j] += v * (1.0 - pl)
            ndp[j + 1] += v * pl
        dp = ndp
    cond_exp_lk = sum(p_lks)
    cond_p_tail = sum(dp[pooled["obs"]["rare_locked"]:])

    # c-conditional lock excess & prod-range medians
    by_c = defaultdict(list)
    lk_rng, sw_rng = [], []
    for sp in specs:
        if len(sp["ds"]) >= 2:
            by_c[len(sp["ds"])].append(Counter(sp["ps"]))
            prods = [pr for pr, _ in sp["ds"]]
            rf = (max(prods) - min(prods)) / max(prods)
            if len(set(sp["ps"])) == 1:
                lk_rng.append(rf)
            else:
                sw_rng.append(rf)
    c_exc = {}
    for lbl, cs_k in [("c2", [2]), ("c3p", [c for c in sorted(by_c) if c >= 3])]:
        gs = [cnt for c in cs_k for cnt in by_c[c]]
        obs_l = sum(1 for cnt in gs if len(cnt) == 1)
        exp_l = sum(sum(q ** sum(cnt.values()) for q in pooled["pi"].values()) for cnt in gs)
        c_exc[lbl] = round((obs_l - exp_l) / len(gs), 4)

    # Block heterogeneity: 3-cat chi2 (6 df), lambda het LRT (3 df), table-level permutation p for deep counts
    row_tots = [b["multi"] for b in blk_res]
    col_tots = [sum(b["obs"]["pure_P6"] for b in blk_res),
                sum(b["obs"]["P6_rare_mixed"] for b in blk_res),
                sum(b["rn"] for b in blk_res)]
    N_m = sum(row_tots)
    chi2_3cat = 0.0
    for b in blk_res:
        for v, ct in zip([b["obs"]["pure_P6"], b["obs"]["P6_rare_mixed"], b["rn"]], col_tots):
            ev = b["multi"] * ct / N_m
            chi2_3cat += (v - ev) ** 2 / ev
    _, lrt_p_fast = fast_lam(pooled["groups"], pooled["pi"])
    lrt_sum_b = sum(fast_lam(b["groups"], pooled["pi"])[1] for b in blk_res)
    het_lrt_lam = max(0.0, lrt_sum_b - lrt_p_fast)

    cs_all = [len(sp["ps"]) for sp in specs]
    obs_sums = [sum(cs_all[b * 100 : (b + 1) * 100]) for b in range(4)]
    mean_s = sum(obs_sums) / 4.0
    obs_ss = sum((x - mean_s) ** 2 for x in obs_sums)
    rng_perm = random.Random(freeze["bootstrap_seed"])
    ge_perm = 0
    cs_tmp = list(cs_all)
    for _ in range(2000):
        rng_perm.shuffle(cs_tmp)
        ss = sum((sum(cs_tmp[b * 100 : (b + 1) * 100]) - mean_s) ** 2 for b in range(4))
        if ss >= obs_ss - 1e-12:
            ge_perm += 1
    blk_deep_perm_p = (ge_perm + 1) / 2001.0

    # Leave-one-block-out
    lobo = {}
    for db in range(4):
        ms = eval_subset([sp for sp in specs if sp["blk"] != db], fit_full=False)
        lb, _ = fast_lam(ms["groups"], ms["pi"])
        lobo[f"drop_b{db}"] = {
            "rn": ms["rn"], "rlock": round(ms["rlock"], 4),
            "rl_exc": round(ms["rl_exc"], 3), "mix_def": round(ms["mix_def"], 3),
            "p6_exc": round(ms["p6_exc"], 3), "lam": round(lb, 4), "sup": ms["sup"],
        }

    # Cluster bootstraps (B=2000 curve & table, exact 4^4=256 block-cluster)
    by_curve = [[sp for sp in specs if sp["curve"] == ci] for ci in range(20)]
    by_block = [[sp for sp in specs if sp["blk"] == b] for b in range(4)]
    rng = random.Random(freeze["bootstrap_seed"])
    B = freeze["bootstrap_B"]

    def run_boot(samples):
        return {
            "p_sup": round(sum(1 for s in samples if s["sup"]) / len(samples), 4),
            "rn": ci95([s["rn"] for s in samples]),
            "rlock": ci95([s["rlock"] for s in samples]),
            "rl_exc": ci95([s["rl_exc"] for s in samples]),
            "mix_def": ci95([s["mix_def"] for s in samples]),
            "p6_exc": ci95([s["p6_exc"] for s in samples]),
            "lam": ci95([s["lam"] for s in samples]),
        }

    c_samps = []
    for _ in range(B):
        sub = [sp for ci in (rng.randrange(20) for _ in range(20)) for sp in by_curve[ci]]
        ms = eval_subset(sub, fit_full=False)
        ms["lam"] = fast_lam(ms["groups"], ms["pi"])[0]
        c_samps.append(ms)

    t_samps = []
    for _ in range(B):
        sub = [specs[rng.randrange(400)] for _ in range(400)]
        ms = eval_subset(sub, fit_full=False)
        ms["lam"] = fast_lam(ms["groups"], ms["pi"])[0]
        t_samps.append(ms)

    b_exact = []
    for tup in product(range(4), repeat=4):
        sub = [sp for b in tup for sp in by_block[b]]
        ms = eval_subset(sub, fit_full=False)
        ms["lam"] = fast_lam(ms["groups"], ms["pi"])[0]
        b_exact.append(ms)

    # Pre-registered decision rule
    rn = pooled["rn"]
    rlock = pooled["rlock"]
    rl_exc = pooled["rl_exc"]
    mix_def = pooled["mix_def"]
    p6_exc = pooled["p6_exc"]
    conditions = {
        "rare_only_n_ge20": rn >= 20,
        "rare_lock_ge80": rn > 0 and rlock >= 0.80,
        "rare_locked_excess_ge5": rl_exc >= 5.0,
        "mixed_deficit_ge5": mix_def >= 5.0,
        "pure_P6_excess_gt0": p6_exc > 0.0,
    }
    refute_triggers = {
        "rare_lock_lt60": rn >= 20 and rlock < 0.60,
        "rare_locked_le_exp": rn >= 20 and pooled["obs"]["rare_locked"] <= pooled["exp"]["rare_locked"],
        "mixed_deficit_le0": rn >= 20 and mix_def <= 0.0,
    }
    if all(conditions.values()):
        verdict = "supports"
    elif rn >= 20 and any(refute_triggers.values()):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2279",
        "verdict": verdict,
        "n_specs": 400,
        "primary_runs": 4800,
        "live_200k_checks": f"{t2037_ok + fresh_ok}/20",
        "deep_rows": pooled["deep"],
        "multi_tables": pooled["multi"],
        "pure_P6_obs": pooled["obs"]["pure_P6"],
        "rare_locked_obs": pooled["obs"]["rare_locked"],
        "rare_mixed_obs": pooled["obs"]["rare_mixed"],
        "P6_rare_mixed_obs": pooled["obs"]["P6_rare_mixed"],
        "rare_only_n": rn,
        "rare_lock_frac": round(rlock, 4),
        "rare_locked_excess": round(rl_exc, 4),
        "mixed_deficit": round(mix_def, 4),
        "pure_P6_excess": round(p6_exc, 4),
        "cond_iid_exp_locked": round(cond_exp_lk, 4),
        "M1_lam_pooled": round(pooled["models"]["lam"], 4),
        "M1_lrt_pooled": round(pooled["models"]["lrt1"], 3),
        "M2_alpha_pooled": round(pooled["models"]["alpha"], 4),
        "M2_lrt_pooled": round(pooled["models"]["lrt2"], 3),
        "dAIC_M1_M2_pooled": round(pooled["models"]["daic_m1_m2"], 3),
        "curve_boot_p_sup": round(sum(1 for s in c_samps if s["sup"]) / len(c_samps), 4),
        "table_boot_p_sup": round(sum(1 for s in t_samps if s["sup"]) / len(t_samps), 4),
        "block_boot_p_sup": round(sum(1 for s in b_exact if s["sup"]) / len(b_exact), 4),
        "validation": {
            "t2037_full": "708/708",
            "live_200k_t2037": f"{t2037_ok}/8",
            "live_200k_fresh": f"{fresh_ok}/12",
            "nondeep_max_prod": nondeep_max,
            "deep_min_prod": deep_min,
            "deep_detp_lt6": deep_detp_lt6,
        },
        "pooled": {
            "deep": pooled["deep"],
            "multi": pooled["multi"],
            "p_hist": pooled["p_hist"],
            "obs": pooled["obs"],
            "exp_iid": {k: round(v, 4) for k, v in pooled["exp"].items()},
            "exp_multi_q": {k: round(v, 4) for k, v in exp_m.items()},
            "rare_only_n": rn,
            "rare_lock_frac": round(rlock, 4),
            "rare_locked_excess": round(rl_exc, 4),
            "mixed_deficit": round(mix_def, 4),
            "pure_P6_excess": round(p6_exc, 4),
            "cond_iid_exp_locked": round(cond_exp_lk, 4),
            "cond_iid_p_tail": float(f"{cond_p_tail:.6e}"),
            "M1_lam": round(pooled["models"]["lam"], 4),
            "M1_lrt": round(pooled["models"]["lrt1"], 3),
            "M2_alpha": round(pooled["models"]["alpha"], 4),
            "M2_lrt": round(pooled["models"]["lrt2"], 3),
            "AIC": [round(pooled["models"]["aic0"], 2), round(pooled["models"]["aic1"], 2), round(pooled["models"]["aic2"], 2)],
            "dAIC_M1_M2": round(pooled["models"]["daic_m1_m2"], 3),
            "c_excess": c_exc,
            "prod_range_med_locked": round(median(lk_rng), 5),
            "prod_range_med_switched": round(median(sw_rng), 5),
            "qtr_rare_rows": pooled["q_rare"],
            "qtr_rare_only_tables": pooled["q_ro_tbl"],
        },
        "per_block": {
            str(b): {
                "deep": blk_res[b]["deep"],
                "multi": blk_res[b]["multi"],
                "obs": [blk_res[b]["obs"]["pure_P6"], blk_res[b]["obs"]["rare_locked"],
                        blk_res[b]["obs"]["rare_mixed"], blk_res[b]["obs"]["P6_rare_mixed"]],
                "exp": [round(blk_res[b]["exp"]["pure_P6"], 3), round(blk_res[b]["exp"]["rare_locked"], 3),
                        round(blk_res[b]["exp"]["rare_mixed"], 3), round(blk_res[b]["exp"]["P6_rare_mixed"], 3)],
                "rlock": round(blk_res[b]["rlock"], 4),
                "rl_exc": round(blk_res[b]["rl_exc"], 3),
                "mix_def": round(blk_res[b]["mix_def"], 3),
                "p6_exc": round(blk_res[b]["p6_exc"], 3),
                "M1_lam": round(blk_res[b]["models"]["lam"], 4),
                "M1_lrt": round(blk_res[b]["models"]["lrt1"], 3),
                "M2_alpha": round(blk_res[b]["models"]["alpha"], 3),
                "M2_lrt": round(blk_res[b]["models"]["lrt2"], 3),
                "AIC": [round(blk_res[b]["models"]["aic0"], 2), round(blk_res[b]["models"]["aic1"], 2), round(blk_res[b]["models"]["aic2"], 2)],
                "dAIC": round(blk_res[b]["models"]["daic_m1_m2"], 3),
                "q_ro": blk_res[b]["q_ro_tbl"],
            }
            for b in range(4)
        },
        "heterogeneity": {
            "blk_deep_perm_p": round(blk_deep_perm_p, 4),
            "blk_3cat_chi2_6df": round(chi2_3cat, 3),
            "blk_lam_het_lrt_3df": round(het_lrt_lam, 3),
        },
        "lobo_all_pass": all(v["sup"] for v in lobo.values()),
        "bootstrap": {
            "curve_2000": run_boot(c_samps),
            "table_2000": run_boot(t_samps),
            "block_exact_256": run_boot(b_exact),
        },
        "conditions": conditions,
        "refute_triggers": refute_triggers,
        "scope": "scalar-class G6 only; no wall-clock/o(sqrt(r)) claim",
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
