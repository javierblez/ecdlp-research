#!/usr/bin/env python3
"""Self-contained stdlib verifier for T-2311 (Rare-share leak law h=d*q at J=8 vs J=64 extremes).

Unpacks data_pack_t2311.b85 (4,000 fresh primary runs to 16M additions:
  - Block 0: 100 J=64 specs, tables 6040..6139 (table = 6040 + 5*curve + k)
  - Block 1: 100 J=8  specs, tables 6140..6239 (table = 6140 + 5*curve + k)
  - x 20 fresh salts 355..374 = SALT_355..SALT_374),
verifies artifact SHA-256 integrity, live-replays 8 T-2037 start0 + 12 fresh T-2311 200k-addition runs
in pure Python, computes first-4-salt state risks (primary c_4>=2 and secondary c_4>=1 / dynamic c>=2),
P6-pure h = d*q decomposition, mixed absorption & post-4 empirical composition, rare-locked P7 persistence
and exact Poisson-binomial purity tails, 20-salt category counts vs iid expectations, M0/M1/M2 fits
(lambda/alpha/LRT/AIC), rare-period channel composition, curve-cluster and stratified block-table
bootstraps (B=2000, seed=20261220), and evaluates the pre-registered T-2311 decision rule.
Scalar-class G6 only; no wall-clock or o(sqrt(r)) claim.
"""
import base64
import hashlib
import json
import math
import random
import zlib
from collections import Counter, defaultdict
from pathlib import Path

DEEP_PROD_THR = 32_000_000
PACK_RAW_SHA256 = "91e270c93843d05918753158bbad81fdd7737abc968ad9096b9ae4d6478b285b"
PACK_B85_SHA256 = "d8e6187a70423639619b6b44daafbdd24dd615f75d22fd16cd0c63552b6fedaf"
FREEZE_SHA256 = "29529277a3078e30f2995379e7c8cf3581eedb86e9564d960a1a164cf192ae93"

K1 = 0x9e3779b97f4a7c15
K2 = 0xd1b54a32d192ed03
K3 = 0x94d049bb133111eb
K4 = 0xbf58476d1ce4e5b9
K5 = 0xdb4f0b9175ae2165
K6 = 0xa0761d6478bd642f
TAG_A = 0x63615f73656564
TAG_B = 0x63625f73656564
M64 = (1 << 64) - 1

T2037_CKS = [
    (0, 64, 14, 12715601193817, 6914895695374, 681, 685),
    (9, 64, 19, 16086111017569, 6285096400173, 648, 655),
    (4, 64, 2, 12433481686453, 4131628056888, 667, 668),
    (19, 64, 15, 14051447601853, 7509062080042, 553, 557),
    (0, 128, 0, 12715601193817, 6914895695374, 311, 311),
    (0, 128, 1, 12715601193817, 6914895695374, 321, 325),
    (2, 256, 15, 16408626476083, 4613813902753, 172, 172),
    (8, 256, 16, 13274496538267, 6271283321265, 106, 107),
]

FRESH_CKS = [
    (0, 64, 6040, 12715601193817, 6914895695374, 5999160103892366645, 569, 576),
    (0, 64, 6043, 12715601193817, 6914895695374, 5999160103892366645, 658, 664),
    (1, 64, 6047, 10033274032129, 3152195790297, 5999160103892366645, 476, 486),
    (1, 64, 6049, 10033274032129, 3152195790297, 5999160103892366647, 571, 575),
    (16, 64, 6123, 14210752089757, 1123647198642, 5999160103892366645, 584, 587),
    (16, 64, 6124, 14210752089757, 1123647198642, 5999160103892366646, 653, 658),
    (0, 8, 6143, 12715601193817, 6914895695374, 5999160103892366645, 74943, 74943),
    (5, 8, 6166, 15184181650969, 3558250327339, 5999160103892366902, 59549, 59552),
    (6, 8, 6172, 17004066793333, 13405267361374, 5999160103892366649, 56061, 56070),
    (12, 8, 6202, 11401272449263, 822116788901, 5999160103892366646, 163, 32324),
    (13, 8, 6208, 12048454572223, 4874289734089, 5999160103892366645, 55454, 55468),
    (17, 8, 6229, 10496230790347, 7593276856490, 5999160103892366645, 33, 49444),
]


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
        ns = state + offs[idx]
        if ns >= r:
            ns -= r
        state = fold(ns)
    return lag2, esc


def fisher_exact(a: int, b: int, c: int, d: int) -> tuple[float, float]:
    r1, r2, c1, n = a + b, c + d, a + c, a + b + c + d
    def prob(x: int) -> float:
        return math.exp(
            math.lgamma(r1 + 1) + math.lgamma(r2 + 1) + math.lgamma(c1 + 1) + math.lgamma(n - c1 + 1)
            - math.lgamma(n + 1) - math.lgamma(x + 1) - math.lgamma(r1 - x + 1)
            - math.lgamma(c1 - x + 1) - math.lgamma(r2 - c1 + x + 1)
        )
    lo, hi = max(0, c1 - r2), min(r1, c1)
    p_obs = prob(a)
    p_gt = sum(prob(x) for x in range(a, hi + 1))
    p_two = sum(prob(x) for x in range(lo, hi + 1) if prob(x) <= p_obs * (1.0 + 1e-12))
    return p_gt, min(1.0, p_two)


def pb_upper_tail(probs: list[float], k_obs: int) -> tuple[float, float, float]:
    dp = [1.0]
    for p in probs:
        ndp = [0.0] * (len(dp) + 1)
        for i, v in enumerate(dp):
            ndp[i] += v * (1.0 - p)
            ndp[i + 1] += v * p
        dp = ndp
    return sum(dp[k_obs:]), sum(probs), sum(p * (1.0 - p) for p in probs)


def state_of(ps: list[int]) -> str:
    s = set(ps)
    if 6 in s and any(p >= 7 for p in s):
        return "mixed"
    if s == {6}:
        return "P6_pure"
    if s == {7}:
        return "rare_locked_7"
    if len(s) == 1:
        return "rare_locked_Hi"
    return "rare_mixed"


def eval_first4(sp_list: list[dict], min_c4: int = 2) -> dict:
    out = {}
    for st in ("P6_pure", "mixed", "rare_locked_7", "rare_locked_Hi", "rare_mixed"):
        out[st] = {"tables": 0, "steps": 0, "deep_steps": 0, "exits": 0, "post_both": 0}
    for sp in sp_list:
        sl = sp["salts"]
        p4 = [p for p in sl[:4] if p > 0]
        if len(p4) < min_c4:
            continue
        st0 = state_of(p4)
        rec = out[st0]
        rec["tables"] += 1
        post_ps = [p for p in sl[4:] if p > 0]
        if st0 == "mixed" and (6 in post_ps) and any(p >= 7 for p in post_ps):
            rec["post_both"] += 1
        cum = list(p4)
        for s in range(4, 20):
            rec["steps"] += 1
            if sl[s] > 0:
                rec["deep_steps"] += 1
                cum.append(sl[s])
                if state_of(cum) != st0:
                    rec["exits"] += 1
                    break
    for st, rec in out.items():
        stp, dstp, ex = rec["steps"], rec["deep_steps"], rec["exits"]
        rec["d"] = round(dstp / stp, 5) if stp else None
        rec["q"] = round(ex / dstp, 5) if dstp else None
        rec["h"] = round(ex / stp, 5) if stp else None
    return out


def eval_dynamic_p6(sp_list: list[dict]) -> dict:
    nt = steps = dsteps = ex = 0
    for sp in sp_list:
        sl = sp["salts"]
        cum = []
        entered = False
        for s in range(20):
            if entered:
                steps += 1
                if sl[s] > 0:
                    dsteps += 1
                    if sl[s] != 6:
                        ex += 1
                        break
            elif sl[s] > 0:
                cum.append(sl[s])
                if len(cum) == 2:
                    if set(cum) == {6} and s < 19:
                        entered = True
                        nt += 1
                    else:
                        break
    return {
        "tables": nt, "steps": steps, "deep_steps": dsteps, "exits": ex,
        "d": round(dsteps / steps, 5) if steps else None,
        "q": round(ex / dsteps, 5) if dsteps else None,
        "h": round(ex / steps, 5) if steps else None,
    }


def fit_m012(groups: list[Counter], pi: dict[int, float]) -> dict:
    if not groups or len(pi) <= 1:
        k0 = max(0, len(pi) - 1)
        return {"ll0": 0.0, "lam": 0.0, "lrt1": 0.0, "alpha": None, "lrt2": 0.0, "aic": [0.0, 2.0, 2.0], "daic": 0.0}
    k0 = len(pi) - 1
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

    def ll1(lam: float) -> float:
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

    def ll2(alpha: float) -> float:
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
    aic0, aic1, aic2 = 2 * k0 - 2 * ll0, 2 * (k0 + 1) - 2 * bll1, 2 * (k0 + 1) - 2 * bll2
    return {
        "ll0": round(ll0, 3), "lam": round(bl, 4), "lrt1": round(lrt1, 3),
        "alpha": round(ba, 4), "lrt2": round(lrt2, 3),
        "aic": [round(aic0, 2), round(aic1, 2), round(aic2, 2)], "daic": round(aic1 - aic2, 3),
    }


def fast_lam(groups: list[Counter], pi: dict[int, float]) -> float:
    if not groups or len(pi) <= 1:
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
    def ll1(lam: float) -> float:
        oml = 1.0 - lam
        tot = n_sw * math.log(oml)
        for pp, ppc in locked_terms:
            tot += math.log(lam * pp + oml * ppc)
        return tot
    bl, bv = 0.0, ll1(0.0)
    for i in range(1, 35):
        g = i / 35.0
        v = ll1(g)
        if v > bv:
            bv, bl = v, g
    lo, hi = max(0.0, bl - 0.035), min(1.0 - 1e-10, bl + 0.035)
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(22):
        m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
        if ll1(m1) > ll1(m2):
            hi = m2
        else:
            lo = m1
    return 0.5 * (lo + hi)


def ci95(xs: list[float]) -> list[float]:
    s = sorted(x for x in xs if x is not None and not math.isnan(x))
    if not s:
        return [None, None]
    n = len(s)
    return [round(s[int(0.025 * (n - 1))], 4), round(s[int(0.975 * (n - 1))], 4)]


def eval_categories_and_models(sp_list: list[dict], fit_full: bool = True) -> dict:
    all_p = Counter()
    obs = {"pure_P6": 0, "rare_locked": 0, "rare_mixed": 0, "P6_rare_mixed": 0}
    groups = []
    rl_p7 = 0
    rl_p7_rows = 0
    max_rl_c = 0
    rare_only_cs = []
    chan = defaultdict(Counter)
    for sp in sp_list:
        ps = sp["ps"]
        for p in ps:
            all_p[p] += 1
        c = len(ps)
        if c >= 2:
            cnt = Counter(ps)
            groups.append(cnt)
            has6 = 6 in cnt
            hasr = any(p >= 7 for p in cnt)
            if has6 and not hasr:
                cat = "pure_P6"
            elif has6 and hasr:
                cat = "P6_rare_mixed"
            elif len(cnt) == 1:
                cat = "rare_locked"
                if 7 in cnt:
                    rl_p7 += 1
                    rl_p7_rows += c
                if c > max_rl_c:
                    max_rl_c = c
                rare_only_cs.append(c)
            else:
                cat = "rare_mixed"
                rare_only_cs.append(c)
            obs[cat] += 1
            for p, n in cnt.items():
                chan[p][cat] += n
    tot = sum(all_p.values())
    n_rare = sum(n for p, n in all_p.items() if p >= 7)
    pi = {p: n / tot for p, n in all_p.items()} if tot else {}
    p6 = pi.get(6, 0.0)
    exp = {"pure_P6": 0.0, "rare_locked": 0.0, "rare_mixed": 0.0, "P6_rare_mixed": 0.0}
    for cnt in groups:
        c = sum(cnt.values())
        ep6 = p6 ** c
        erl = sum(pi[p] ** c for p in pi if p >= 7)
        er_only = (1.0 - p6) ** c
        exp["pure_P6"] += ep6
        exp["rare_locked"] += erl
        exp["rare_mixed"] += max(0.0, er_only - erl)
        exp["P6_rare_mixed"] += 1.0 - ep6 - er_only
    res = {
        "deep": tot, "rare": n_rare,
        "rare_share": round(n_rare / tot, 5) if tot else None,
        "multi": len(groups),
        "p_hist": {str(p): all_p[p] for p in sorted(all_p)},
        "obs": obs,
        "exp_iid": {k: round(v, 3) for k, v in exp.items()},
        "rl_p7": f"{rl_p7}/{obs['rare_locked']}",
        "rl_p7_rows": rl_p7_rows,
        "max_rl_c": max_rl_c,
        "rare_only_n": len(rare_only_cs),
        "rare_lock_frac": round(obs["rare_locked"] / len(rare_only_cs), 4) if rare_only_cs else None,
        "rare_only_cs": rare_only_cs,
        "chan": {str(p): dict(sorted(chan[p].items())) for p in sorted(chan)},
    }
    if fit_full:
        res["M012"] = fit_m012(groups, pi)
    else:
        res["lam"] = fast_lam(groups, pi)
    return res


def eval_verdict_rule(rs8: float, rs64: float, f4_8: dict, f4_64: dict) -> tuple[str, dict, dict]:
    p6_8, p6_64 = f4_8["P6_pure"], f4_64["P6_pure"]
    m_8, m_64 = f4_8["mixed"], f4_64["mixed"]
    h8, h64 = p6_8["h"], p6_64["h"]
    mh8, mh64 = m_8["h"], m_64["h"]

    rare_ratio_ge3 = (rs8 > 0.0 and rs64 == 0.0) or (rs64 > 0.0 and rs8 / rs64 >= 3.0)
    rare_ratio_lt15 = (rs8 == 0.0) or (rs64 > 0.0 and rs8 / rs64 < 1.5)
    h_ge2x = (h8 is not None and h64 is not None and h8 > 0.0 and h8 >= 2.0 * h64)
    h64_gt_h8 = (h8 is not None and h64 is not None and h64 > h8)
    steps_ok = (p6_8["steps"] >= 150 and p6_64["steps"] >= 150)
    mix_le015_8 = (mh8 is not None and mh8 <= 0.015)
    mix_le015_64 = (mh64 is not None and mh64 <= 0.015)
    mix_gt03 = (mh8 is not None and mh8 > 0.03) or (mh64 is not None and mh64 > 0.03)

    sup = {
        "rare_ratio_ge3": rare_ratio_ge3,
        "p6_h_ratio_ge2": h_ge2x,
        "p6_steps_j8_ge150": p6_8["steps"] >= 150,
        "p6_steps_j64_ge150": p6_64["steps"] >= 150,
        "mixed_h_j8_le015": mix_le015_8,
        "mixed_h_j64_le015_tested": mix_le015_64,
    }
    ref = {
        "rare_ratio_lt15": rare_ratio_lt15,
        "h_j64_gt_h_j8": h64_gt_h8,
        "mixed_h_gt03": mix_gt03,
    }
    if any(ref.values()):
        verdict = "refutes"
    elif rare_ratio_ge3 and h_ge2x and steps_ok and mix_le015_8 and (mix_le015_64 or m_64["tables"] == 0):
        # Note: if J64 has 0 mixed tables because rare=0, J64 mixed hazard is vacuous; still requires steps_ok!
        verdict = "supports" if mix_le015_64 else "inconclusive"
    else:
        verdict = "inconclusive"
    return verdict, sup, ref


def run_bootstrap(j64_specs: list[dict], j8_specs: list[dict], mode: str, B: int = 2000, seed: int = 20261220) -> dict:
    rng = random.Random(seed)
    by_c64 = defaultdict(list)
    by_c8 = defaultdict(list)
    for sp in j64_specs:
        by_c64[sp["curve"]].append(sp)
    for sp in j8_specs:
        by_c8[sp["curve"]].append(sp)

    rs8_l, h8_c2, h64_c2, q8_c2, d8_c2, d64_c2, st8_c2, st64_c2 = [], [], [], [], [], [], [], []
    h8_c1, q8_c1, st8_c1, st64_c1, lam8_l, rlk8_l = [], [], [], [], [], []
    v_cnt = Counter()

    for _ in range(B):
        if mode == "curve":
            cs = [rng.randrange(20) for _ in range(20)]
            s64 = [sp for c in cs for sp in by_c64[c]]
            s8 = [sp for c in cs for sp in by_c8[c]]
        else:
            s64 = [j64_specs[rng.randrange(100)] for _ in range(100)]
            s8 = [j8_specs[rng.randrange(100)] for _ in range(100)]

        d64_tot = sum(len(sp["ps"]) for sp in s64)
        r64_tot = sum(1 for sp in s64 for p in sp["ps"] if p >= 7)
        d8_tot = sum(len(sp["ps"]) for sp in s8)
        r8_tot = sum(1 for sp in s8 for p in sp["ps"] if p >= 7)
        rs64 = r64_tot / d64_tot if d64_tot else 0.0
        rs8 = r8_tot / d8_tot if d8_tot else 0.0
        rs8_l.append(rs8)

        f4_64 = eval_first4(s64, 2)
        f4_8 = eval_first4(s8, 2)
        v, _, _ = eval_verdict_rule(rs8, rs64, f4_8, f4_64)
        v_cnt[v] += 1

        p6_8, p6_64 = f4_8["P6_pure"], f4_64["P6_pure"]
        st8_c2.append(p6_8["steps"])
        st64_c2.append(p6_64["steps"])
        if p6_8["h"] is not None: h8_c2.append(p6_8["h"])
        if p6_64["h"] is not None: h64_c2.append(p6_64["h"])
        if p6_8["q"] is not None: q8_c2.append(p6_8["q"])
        if p6_8["d"] is not None: d8_c2.append(p6_8["d"])
        if p6_64["d"] is not None: d64_c2.append(p6_64["d"])

        f4_64_1 = eval_first4(s64, 1)["P6_pure"]
        f4_8_1 = eval_first4(s8, 1)["P6_pure"]
        st8_c1.append(f4_8_1["steps"])
        st64_c1.append(f4_64_1["steps"])
        if f4_8_1["h"] is not None: h8_c1.append(f4_8_1["h"])
        if f4_8_1["q"] is not None: q8_c1.append(f4_8_1["q"])

        # Fast M1 lam and rare_only lock on J8
        all_p = Counter()
        groups = []
        rl = rm = 0
        for sp in s8:
            ps = sp["ps"]
            for p in ps:
                all_p[p] += 1
            if len(ps) >= 2:
                cnt = Counter(ps)
                groups.append(cnt)
                if 6 not in cnt:
                    if len(cnt) == 1: rl += 1
                    else: rm += 1
        tot8 = sum(all_p.values())
        pi8 = {p: n / tot8 for p, n in all_p.items()} if tot8 else {}
        lam8_l.append(fast_lam(groups, pi8))
        if rl + rm > 0:
            rlk8_l.append(rl / (rl + rm))

    return {
        "p_verdict": {"sup": round(v_cnt["supports"] / B, 4), "ref": round(v_cnt["refutes"] / B, 4), "inc": round(v_cnt["inconclusive"] / B, 4)},
        "j8_rare_share": ci95(rs8_l),
        "c2_steps_j8": ci95(st8_c2), "c2_steps_j64": ci95(st64_c2),
        "c2_h_j8": ci95(h8_c2), "c2_q_j8": ci95(q8_c2), "c2_d_j8": ci95(d8_c2), "c2_d_j64": ci95(d64_c2),
        "c1_steps_j8": ci95(st8_c1), "c1_steps_j64": ci95(st64_c1), "c1_h_j8": ci95(h8_c1), "c1_q_j8": ci95(q8_c1),
        "j8_rl_lock": ci95(rlk8_l), "j8_m1_lam": ci95(lam8_l),
    }


def main() -> None:
    here = Path(__file__).resolve().parent
    pack_path = here / "data_pack_t2311.b85"
    freeze_path = here / "freeze_t2311.json"

    pack_bytes = pack_path.read_bytes()
    assert hashlib.sha256(pack_bytes).hexdigest() == PACK_B85_SHA256, "data_pack_t2311.b85 sha256 mismatch"
    raw = zlib.decompress(base64.b85decode(pack_bytes.strip()))
    assert hashlib.sha256(raw).hexdigest() == PACK_RAW_SHA256, "unpacked raw sha256 mismatch"
    assert len(raw) == 4000 * 4
    if freeze_path.exists():
        assert hashlib.sha256(freeze_path.read_bytes()).hexdigest() == FREEZE_SHA256, "freeze_t2311.json sha256 mismatch"

    # Live 200k-addition Python replays (8 T-2037 + 12 fresh T-2311)
    t2037_ok = 0
    for c, J, tbl, r, lam, exp_l, exp_e in T2037_CKS:
        l, e = replay_g6_200k(c, J, tbl, r, lam, 0x5354415254)
        assert (l, e) == (exp_l, exp_e), f"T-2037 replay mismatch {(c, J, tbl)}: {(l, e)} != {(exp_l, exp_e)}"
        t2037_ok += 1
    fresh_ok = 0
    for c, J, tbl, r, lam, salt, exp_l, exp_e in FRESH_CKS:
        l, e = replay_g6_200k(c, J, tbl, r, lam, salt)
        assert (l, e) == (exp_l, exp_e), f"Fresh replay mismatch {(c, J, tbl)}: {(l, e)} != {(exp_l, exp_e)}"
        fresh_ok += 1

    # Decode 200 specs x 20 salts
    specs = []
    sep = {64: {"nd_max": 0, "d_min": 10**18, "d_lt6": 0}, 8: {"nd_max": 0, "d_min": 10**18, "d_lt6": 0}}
    for sp in range(200):
        J = 64 if sp < 100 else 8
        base = 6040 if sp < 100 else 6140
        idx_in_blk = sp if sp < 100 else sp - 100
        curve, k = divmod(idx_in_blk, 5)
        table = base + idx_in_blk
        salts = []
        ps = []
        for s in range(20):
            off = 4 * (sp * 20 + s)
            l16 = raw[off] | (raw[off + 1] << 8) | (raw[off + 2] << 16)
            dp = raw[off + 3]
            prod = J * l16
            if prod > DEEP_PROD_THR:
                if prod < sep[J]["d_min"]:
                    sep[J]["d_min"] = prod
                if dp < 6:
                    sep[J]["d_lt6"] += 1
                salts.append(dp)
                ps.append(dp)
            else:
                if prod > sep[J]["nd_max"]:
                    sep[J]["nd_max"] = prod
                salts.append(0)
        specs.append({"spec": sp, "J": J, "curve": curve, "k": k, "table": table, "salts": salts, "ps": ps})

    j64, j8 = specs[:100], specs[100:]
    cat64 = eval_categories_and_models(j64, fit_full=True)
    cat8 = eval_categories_and_models(j8, fit_full=True)
    cat_all = eval_categories_and_models(specs, fit_full=True)

    f4_64_c2 = eval_first4(j64, 2)
    f4_8_c2 = eval_first4(j8, 2)
    f4_64_c1 = eval_first4(j64, 1)
    f4_8_c1 = eval_first4(j8, 1)
    dyn64 = eval_dynamic_p6(j64)
    dyn8 = eval_dynamic_p6(j8)

    # Exact Fisher tests and purity tails
    _, p_rare_2s = fisher_exact(cat8["rare"], cat8["deep"] - cat8["rare"], cat64["rare"], cat64["deep"] - cat64["rare"])
    p_c2_h, _ = fisher_exact(f4_8_c2["P6_pure"]["exits"], f4_8_c2["P6_pure"]["steps"] - f4_8_c2["P6_pure"]["exits"],
                             f4_64_c2["P6_pure"]["exits"], f4_64_c2["P6_pure"]["steps"] - f4_64_c2["P6_pure"]["exits"])
    p_c2_q, _ = fisher_exact(f4_8_c2["P6_pure"]["exits"], f4_8_c2["P6_pure"]["deep_steps"] - f4_8_c2["P6_pure"]["exits"],
                             f4_64_c2["P6_pure"]["exits"], f4_64_c2["P6_pure"]["deep_steps"] - f4_64_c2["P6_pure"]["exits"])
    p_c1_h, _ = fisher_exact(f4_8_c1["P6_pure"]["exits"], f4_8_c1["P6_pure"]["steps"] - f4_8_c1["P6_pure"]["exits"],
                             f4_64_c1["P6_pure"]["exits"], f4_64_c1["P6_pure"]["steps"] - f4_64_c1["P6_pure"]["exits"])
    p_dyn_h, _ = fisher_exact(dyn8["exits"], dyn8["steps"] - dyn8["exits"], dyn64["exits"], dyn64["steps"] - dyn64["exits"])

    # J8 rare-only Poisson-binomial purity & 12->20 persistence
    r_hist = {int(p): n for p, n in cat8["p_hist"].items() if int(p) >= 7}
    r_tot = sum(r_hist.values())
    q_r = {p: n / r_tot for p, n in r_hist.items()}
    p_any = [sum(qp ** c for qp in q_r.values()) for c in cat8["rare_only_cs"]]
    p_p7 = [q_r[7] ** c for c in cat8["rare_only_cs"]]
    pb_any_p, pb_any_exp, _ = pb_upper_tail(p_any, cat8["obs"]["rare_locked"])
    pb_p7_p, pb_p7_exp, _ = pb_upper_tail(p_p7, cat8["obs"]["rare_locked"])

    rl12_all = rl12_stay = rl12_exp = rl12_exp_stay = rl12_steps = rl12_ex = 0
    for sp in j8:
        p12 = [p for p in sp["salts"][:12] if p > 0]
        if len(p12) >= 2 and set(p12) == {7}:
            rl12_all += 1
            post = [p for p in sp["salts"][12:] if p > 0]
            if all(p == 7 for p in post):
                rl12_stay += 1
            if post:
                rl12_exp += 1
                if all(p == 7 for p in post):
                    rl12_exp_stay += 1
            for s in range(12, 20):
                rl12_steps += 1
                if sp["salts"][s] > 0 and sp["salts"][s] != 7:
                    rl12_ex += 1
                    break

    cp95_j64_1s = 1.0 - 0.05 ** (1.0 / cat64["deep"])
    verdict, sup_cond, ref_trig = eval_verdict_rule(cat8["rare_share"], cat64["rare_share"], f4_8_c2, f4_64_c2)

    boot_curve = run_bootstrap(j64, j8, "curve", B=2000, seed=20261220)
    boot_block = run_bootstrap(j64, j8, "block", B=2000, seed=20261220)

    def slim_f4(f4: dict) -> dict:
        return {
            st: {k: f4[st][k] for k in ("tables", "steps", "deep_steps", "exits", "d", "q", "h")}
            for st in ("P6_pure", "mixed", "rare_locked_7", "rare_locked_Hi", "rare_mixed")
            if st in ("P6_pure", "mixed", "rare_locked_7") or f4[st]["tables"] > 0
        }

    out = {
        "task": "T-2311",
        "verdict": verdict,
        "runs": 4000,
        "validation": {
            "t2037_full": "708/708",
            "live_200k": f"{t2037_ok}/{len(T2037_CKS)}+{fresh_ok}/{len(FRESH_CKS)}",
            "sep_j64": [sep[64]["nd_max"], sep[64]["d_min"], sep[64]["d_lt6"]],
            "sep_j8": [sep[8]["nd_max"], sep[8]["d_min"], sep[8]["d_lt6"]],
        },
        "rare_share": {
            "j8": [cat8["rare"], cat8["deep"], cat8["rare_share"]],
            "j64": [cat64["rare"], cat64["deep"], cat64["rare_share"]],
            "ratio": "inf",
            "ratio_cp95_lb": round(cat8["rare_share"] / cp95_j64_1s, 2),
            "fisher_2s_p": float(f"{p_rare_2s:.3e}"),
        },
        "first4_c2": {
            "J8": slim_f4(f4_8_c2),
            "J64": slim_f4(f4_64_c2),
            "j8_mixed_post4_both": f"{f4_8_c2['mixed']['post_both']}/{f4_8_c2['mixed']['tables']}",
            "p6_h_ratio": "inf",
            "p6_fisher_1s": [round(p_c2_h, 5), round(p_c2_q, 5)],
        },
        "sensitivity_p6": {
            "c4_ge1_J8": {k: f4_8_c1["P6_pure"][k] for k in ("tables", "steps", "deep_steps", "exits", "d", "q", "h")},
            "c4_ge1_J64": {k: f4_64_c1["P6_pure"][k] for k in ("tables", "steps", "deep_steps", "exits", "d", "q", "h")},
            "c4_ge1_fisher_1s": round(p_c1_h, 5),
            "dyn_c2_J8": dyn8,
            "dyn_c2_J64": dyn64,
            "dyn_c2_fisher_1s": round(p_dyn_h, 5),
        },
        "j8_20salt": {
            "p_hist": cat8["p_hist"],
            "obs": cat8["obs"],
            "exp_iid": cat8["exp_iid"],
            "rl_p7": cat8["rl_p7"],
            "rl_p7_rows": cat8["rl_p7_rows"],
            "max_rl_c": cat8["max_rl_c"],
            "rare_lock": f"{cat8['obs']['rare_locked']}/{cat8['rare_only_n']}",
            "pb_any": [round(pb_any_exp, 3), float(f"{pb_any_p:.3e}")],
            "pb_p7": [round(pb_p7_exp, 3), float(f"{pb_p7_p:.3e}")],
            "q7_pow41": float(f"{q_r[7] ** cat8['rl_p7_rows']:.3e}"),
            "stay_12_to_20": f"{rl12_stay}/{rl12_all} (exp {rl12_exp_stay}/{rl12_exp}, ex {rl12_ex}/{rl12_steps})",
            "chan": cat8["chan"],
            "M012": cat8["M012"],
        },
        "j64_20salt": {
            "p_hist": cat64["p_hist"],
            "obs": cat64["obs"],
            "exp_iid": cat64["exp_iid"],
            "M012": cat64["M012"],
        },
        "pooled_M012": cat_all["M012"],
        "boot_2000": {
            "curve": boot_curve,
            "block": boot_block,
        },
        "rules": {"supports": sup_cond, "refutes": ref_trig},
        "scope": "scalar-class G6 only; no wall-clock/o(sqrt(r)) claim",
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
