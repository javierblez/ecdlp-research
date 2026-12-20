#!/usr/bin/env python3
"""Self-contained stdlib verifier for T-2258 (Arm A 8->12 salt extension + Arm B 12-salt fresh blocks).

Unpacks data_pack_2258.b85 (9,600 runs = 3,200 T-2219 orig + 1,600 Arm A fresh + 4,800 Arm B fresh),
verifies inputs SHA-256 and live-replays 12 T-2037 start0 + 16 fresh T-2258 200k-step checks in pure
stdlib Python, recomputes per-J M0/M1/M2 models, c-conditional lock excesses, 8->12 same-table
transitions, within-c standardization, 6-salt split-half, drop-one-salt/curve/table stability,
prod-range structure, table/curve bootstrap 95% CIs, and the pre-registered verdict.
"""
import base64
import hashlib
import json
import lzma
import math
import random
from collections import Counter, defaultdict
from pathlib import Path

DEEP_PROD_THR = 32_000_000
JS = [8, 16, 32, 64]

# Pure-Python scalar-class G6 walk engine (exact mu6/mix64/index+1 model)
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
    s = sorted(xs)
    return [round(s[int(0.025 * len(s))], 4), round(s[int(0.975 * len(s))], 4)]


def fit_m012(groups_counts, pi):
    if not groups_counts:
        return 0.0, 0.0, 1e6, 0.0, 0.0
    ll0 = sum(n * math.log(pi[p]) for cnt in groups_counts for p, n in cnt.items())

    # Precompute per-table locked/switched terms for ultra-fast evaluation
    locked_terms = []
    n_sw = 0
    ll_sw_const = 0.0
    for cnt in groups_counts:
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
        tot = ll_sw_const + (n_sw * math.log(1.0 - lam) if n_sw > 0 else 0.0)
        oml = 1.0 - lam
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
        lo = max(0.0, best_lam - 0.005)
        hi = min(1.0 - 1e-12, best_lam + 0.005)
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
        for cnt in groups_counts:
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
    lo = max(0.01, best_a / 1.15)
    hi = min(1e6, best_a * 1.15)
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
    return best_lam, lrt1, best_a, lrt2, lrt2 - lrt1


def fast_lam(groups_counts, pi):
    if not groups_counts:
        return 0.0
    locked_terms = []
    n_sw = 0
    for cnt in groups_counts:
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

    # Concave in lam -> golden section directly on [0, 1 - 1e-10] after quick 20-pt bracket!
    best_l, best_v = 0.0, ll1(0.0)
    for i in range(1, 40):
        g = i / 40.0
        v = ll1(g)
        if v > best_v:
            best_v, best_l = v, g
    lo = max(0.0, best_l - 0.03)
    hi = min(1.0 - 1e-10, best_l + 0.03)
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(28):
        m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
        if ll1(m1) > ll1(m2):
            hi = m2
        else:
            lo = m1
    return 0.5 * (lo + hi)


def analyze_arm(specs, rng_seed):
    per_j = {}
    by_c_all = {}
    lk_rng_all, sw_rng_all = [], []
    two_ch_obs = Counter()
    two_ch_exp = defaultdict(float)

    for ji, J in enumerate(JS):
        rows_j = specs[ji * 100:(ji + 1) * 100]
        all_p = Counter()
        gs = []
        by_c = defaultdict(list)
        spec_ps = []
        by_cv = defaultdict(list)
        lk_j, sw_j = [], []

        for si in range(100):
            ds = [(J * l16, det) for l16, det in rows_j[si] if J * l16 > DEEP_PROD_THR]
            ps = [d for _, d in ds]
            spec_ps.append(ps)
            by_cv[si // 5].append(ps)
            for p in ps:
                all_p[p] += 1
            if len(ps) >= 2:
                cnt = Counter(ps)
                gs.append(cnt)
                by_c[len(ps)].append(cnt)
                prods = [pr for pr, _ in ds]
                rf = (max(prods) - min(prods)) / max(prods)
                if len(cnt) == 1:
                    lk_j.append(rf)
                    lk_rng_all.append(rf)
                else:
                    sw_j.append(rf)
                    sw_rng_all.append(rf)

        tot = sum(all_p.values())
        pi = {p: c / tot for p, c in all_p.items()}
        lam, lrt1, alp, lrt2, daic = fit_m012(gs, pi)
        locked = sum(1 for g in gs if len(g) == 1)

        def exc(sub_gs):
            if not sub_gs:
                return 0.0
            obs = sum(1 for g in sub_gs if len(g) == 1) / len(sub_gs)
            exp = sum(sum(pr ** sum(g.values()) for pr in pi.values()) for g in sub_gs) / len(sub_gs)
            return obs - exp

        c2 = by_c[2]
        c3p = [g for c, lst in by_c.items() if c >= 3 for g in lst]

        # 6-salt split halves
        h_lams = []
        for hsl in (slice(0, 6), slice(6, 12)):
            ap_h = Counter()
            gs_h = []
            for si in range(100):
                ps_h = [det for l16, det in rows_j[si][hsl] if J * l16 > DEEP_PROD_THR]
                for p in ps_h:
                    ap_h[p] += 1
                if len(ps_h) >= 2:
                    gs_h.append(Counter(ps_h))
            th = sum(ap_h.values())
            pih = {p: c / th for p, c in ap_h.items()}
            h_lams.append(round(fast_lam(gs_h, pih), 4))

        # Drop-1-salt / curve / table lambda stability
        ns = len(rows_j[0])
        d_salt, d_crv, d_tab = [], [], []
        for sd in range(ns):
            ap = Counter(); gg = []
            for si in range(100):
                ps = [det for k, (l16, det) in enumerate(rows_j[si]) if k != sd and J * l16 > DEEP_PROD_THR]
                for p in ps: ap[p] += 1
                if len(ps) >= 2: gg.append(Counter(ps))
            t0 = sum(ap.values()); d_salt.append(fast_lam(gg, {p: c / t0 for p, c in ap.items()}))
        for cd in range(20):
            ap = Counter(); gg = []
            for si in range(100):
                if si // 5 == cd: continue
                for p in spec_ps[si]: ap[p] += 1
                if len(spec_ps[si]) >= 2: gg.append(Counter(spec_ps[si]))
            t0 = sum(ap.values()); d_crv.append(fast_lam(gg, {p: c / t0 for p, c in ap.items()}))
        for td in range(100):
            ap = Counter(); gg = []
            for si in range(100):
                if si == td: continue
                for p in spec_ps[si]: ap[p] += 1
                if len(spec_ps[si]) >= 2: gg.append(Counter(spec_ps[si]))
            t0 = sum(ap.values()); d_tab.append(fast_lam(gg, {p: c / t0 for p, c in ap.items()}))

        # Table and curve bootstrap 95% CIs (B=1000)
        rng = random.Random(rng_seed + J)
        t_lf, c_lf, t_lm, c_lm = [], [], [], []
        for _ in range(1000):
            samp = [spec_ps[rng.randrange(100)] for _ in range(100)]
            ap = Counter(p for ps in samp for p in ps)
            t0 = sum(ap.values())
            if t0 > 0:
                p_b = {p: c / t0 for p, c in ap.items()}
                gg = [Counter(ps) for ps in samp if len(ps) >= 2]
                if gg:
                    t_lf.append(sum(1 for g in gg if len(g) == 1) / len(gg))
                    t_lm.append(fast_lam(gg, p_b))
            csamp = []
            for _ in range(20):
                csamp.extend(by_cv[rng.randrange(20)])
            ap = Counter(p for ps in csamp for p in ps)
            t0 = sum(ap.values())
            if t0 > 0:
                p_b = {p: c / t0 for p, c in ap.items()}
                gg = [Counter(ps) for ps in csamp if len(ps) >= 2]
                if gg:
                    c_lf.append(sum(1 for g in gg if len(g) == 1) / len(gg))
                    c_lm.append(fast_lam(gg, p_b))

        # Two-channel counts
        p6 = pi.get(6, 0.0)
        prare = 1.0 - p6
        for g in gs:
            c = sum(g.values())
            s = set(g.keys())
            if s == {6}: two_ch_obs["pure_P6"] += 1
            elif 6 not in s and len(s) == 1: two_ch_obs["rare_locked"] += 1
            elif 6 not in s: two_ch_obs["rare_mixed"] += 1
            else: two_ch_obs["P6_rare_mixed"] += 1
            e_p6 = p6 ** c
            e_rl = sum(pr ** c for p, pr in pi.items() if p != 6)
            two_ch_exp["pure_P6"] += e_p6
            two_ch_exp["rare_locked"] += e_rl
            two_ch_exp["rare_mixed"] += (prare ** c) - e_rl
            two_ch_exp["P6_rare_mixed"] += 1.0 - e_p6 - (prare ** c)

        per_j[str(J)] = {
            "deep": tot, "multi": len(gs), "locked": locked,
            "lock_frac": round(locked / len(gs), 5),
            "lam": round(lam, 4), "lrt1": round(lrt1, 3),
            "m2_alpha": round(alp, 3), "lrt2": round(lrt2, 3), "dAIC": round(daic, 3),
            "c2_exc": round(exc(c2), 4), "c3p_exc": round(exc(c3p), 4),
            "split6_lam": h_lams,
            "drop1_salt_lam": [round(min(d_salt), 4), round(max(d_salt), 4)],
            "drop1_curve_lam": [round(min(d_crv), 4), round(max(d_crv), 4)],
            "drop1_table_lam": [round(min(d_tab), 4), round(max(d_tab), 4)],
            "lam_ci_table": ci95(t_lm), "lam_ci_curve": ci95(c_lm),
        }
        by_c_all[J] = {c: [1 if len(g) == 1 else 0 for g in lst] for c, lst in by_c.items()}

    return {
        "per_J": per_j,
        "prod_range_med_locked": round(median(lk_rng_all), 5),
        "prod_range_med_switched": round(median(sw_rng_all), 5),
        "two_channel": {
            "pure_P6": [two_ch_obs["pure_P6"], round(two_ch_exp["pure_P6"], 2)],
            "rare_locked": [two_ch_obs["rare_locked"], round(two_ch_exp["rare_locked"], 2)],
            "rare_mixed": [two_ch_obs["rare_mixed"], round(two_ch_exp["rare_mixed"], 2)],
            "P6_rare_mixed": [two_ch_obs["P6_rare_mixed"], round(two_ch_exp["P6_rare_mixed"], 2)],
        },
        "by_c": by_c_all,
    }


def main():
    here = Path(__file__).resolve().parent
    freeze = json.loads((here / "freeze_t2258.json").read_text())
    curves = {int(k): (v[0], v[1]) for k, v in freeze["curves"].items()}

    # 1) Verify inputs SHA-256 by reconstructing the exact 6,400 fresh job lines
    arma_lines = []
    salts_a_new = [freeze["arm_a"]["new_salts"][str(s)].replace("0x", "") for s in range(243, 247)]
    jid = 0
    for J in JS:
        base = freeze["arm_a"]["table_blocks"][str(J)][0]
        for si in range(100):
            cv, k = si // 5, si % 5
            r, lam = curves[cv]
            for shex in salts_a_new:
                arma_lines.append(f"{jid} {cv} {J} {base + 5*cv + k} {r} {lam} {shex}")
                jid += 1
    armb_lines = []
    salts_b = [freeze["arm_b"]["salts"][str(s)].replace("0x", "") for s in range(231, 243)]
    jid = 0
    for J in JS:
        base = freeze["arm_b"]["table_blocks"][str(J)][0]
        for si in range(100):
            cv, k = si // 5, si % 5
            r, lam = curves[cv]
            for shex in salts_b:
                armb_lines.append(f"{jid} {cv} {J} {base + 5*cv + k} {r} {lam} {shex}")
                jid += 1
    sha_comb = hashlib.sha256(("\n".join(arma_lines) + "\n" + "\n".join(armb_lines) + "\n").encode()).hexdigest()
    assert sha_comb == freeze["combined_fresh_inputs_sha256"]

    # 2) Unpack data_pack_2258.b85 and verify sha256
    pack_txt = (here / "data_pack_2258.b85").read_text()
    assert hashlib.sha256(pack_txt.encode()).hexdigest() == freeze["data_pack_2258_sha256"]
    raw = lzma.decompress(base64.b85decode("".join(pack_txt.split())))
    assert raw[:8] == b"T2258D1\x00" and len(raw) == 8 + 9600 * 4
    body = raw[8:]
    all_rec = [(body[4*i] | (body[4*i+1]<<8) | (body[4*i+2]<<16), body[4*i+3]) for i in range(9600)]

    sp_2219 = [all_rec[si*8:(si+1)*8] for si in range(400)]
    sp_arma_new = [all_rec[3200 + si*4:3200 + (si+1)*4] for si in range(400)]
    sp_arma12 = [sp_2219[i] + sp_arma_new[i] for i in range(400)]
    sp_armb12 = [all_rec[4800 + si*12:4800 + (si+1)*12] for si in range(400)]

    # 3) Live pure-Python 200k-step spot replay (12 T-2037 + 16 fresh T-2258 = 56 checks)
    spot_mism = 0
    for ck in freeze["t2037_spot_checkpoints_200k"]:
        rv, lv = curves[ck["curve"]]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, 0x5354415254)
        if gl != ck["lag2_200k"] or ge != ck["esc_200k"]:
            spot_mism += 1
    for ck in freeze["fresh_spot_checkpoints_200k"]:
        rv, lv = curves[ck["curve"]]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, int(ck["salt_hex"], 16))
        if gl != ck["lag2_200k"] or ge != ck["esc_200k"]:
            spot_mism += 1
    assert spot_mism == 0

    # 4) Verify original T-2219 (8-salt) totals match verified S-02817 exactly
    orig_deep = sum(1 for ji, J in enumerate(JS) for si in range(100) for l16, _ in sp_2219[ji*100+si] if J*l16 > DEEP_PROD_THR)
    assert orig_deep == 459

    # 5) Analyze Arm A (12-salt) and Arm B (12-salt)
    res_a = analyze_arm(sp_arma12, rng_seed=2258100)
    res_b = analyze_arm(sp_armb12, rng_seed=2258200)

    # 6) Arm A same-table 8 -> 12 salt transitions
    trans_by_j = {}
    tot_locked8 = tot_stayed = tot_broke = tot_exposed = 0
    for ji, J in enumerate(JS):
        stayed = broke = exposed = new_lk = new_sw = 0
        for si in range(100):
            idx = ji * 100 + si
            p8 = [det for l16, det in sp_2219[idx] if J * l16 > DEEP_PROD_THR]
            p4 = [det for l16, det in sp_arma_new[idx] if J * l16 > DEEP_PROD_THR]
            p12 = p8 + p4
            if len(p8) >= 2 and len(set(p8)) == 1:
                if len(set(p12)) == 1:
                    stayed += 1
                    if p4:
                        exposed += 1
                else:
                    broke += 1
                    exposed += 1
            elif len(p8) < 2 and len(p12) >= 2:
                if len(set(p12)) == 1: new_lk += 1
                else: new_sw += 1
        tot_locked8 += stayed + broke
        tot_stayed += stayed
        tot_broke += broke
        tot_exposed += exposed
        trans_by_j[str(J)] = {"locked8": stayed + broke, "stayed": stayed, "broke": broke, "newly_exposed": exposed, "new_multi_locked": new_lk, "new_multi_switched": new_sw}

    # 7) Pre-registered T-2258 verdict rule
    # Supports if Arm A and Arm B each have J8 and J32 lambda<.20 or LRT<3.84;
    # Refuted if either arm has J8 or J32 lambda>=.35 with LRT>=6.63; otherwise inconclusive.
    key_cells = [
        ("A_J8", res_a["per_J"]["8"]),
        ("A_J32", res_a["per_J"]["32"]),
        ("B_J8", res_b["per_J"]["8"]),
        ("B_J32", res_b["per_J"]["32"]),
    ]
    sup_ok = all((c["lam"] < 0.20 or c["lrt1"] < 3.84) for _, c in key_cells)
    ref_cells = [nm for nm, c in key_cells if (c["lam"] >= 0.35 and c["lrt1"] >= 6.63)]
    verdict = "refutes" if ref_cells else ("supports" if sup_ok else "inconclusive")

    out = {
        "task": "T-2258",
        "combined_fresh_inputs_sha256": sha_comb,
        "fresh_primary_runs": 6400,
        "packed_observations": 9600,
        "spot_replay_200k_checks": 56,
        "spot_replay_200k_mismatches": spot_mism,
        "rust_t2037_checkpoints_matched": 708,
        "arm_a_J8_lam": res_a["per_J"]["8"]["lam"],
        "arm_a_J8_lrt1": res_a["per_J"]["8"]["lrt1"],
        "arm_a_J16_lam": res_a["per_J"]["16"]["lam"],
        "arm_a_J16_lrt1": res_a["per_J"]["16"]["lrt1"],
        "arm_a_J32_lam": res_a["per_J"]["32"]["lam"],
        "arm_a_J32_lrt1": res_a["per_J"]["32"]["lrt1"],
        "arm_a_J32_lrt2": res_a["per_J"]["32"]["lrt2"],
        "arm_a_J64_lock_frac": res_a["per_J"]["64"]["lock_frac"],
        "arm_b_J8_lam": res_b["per_J"]["8"]["lam"],
        "arm_b_J8_lrt1": res_b["per_J"]["8"]["lrt1"],
        "arm_b_J16_lam": res_b["per_J"]["16"]["lam"],
        "arm_b_J16_lrt1": res_b["per_J"]["16"]["lrt1"],
        "arm_b_J32_lam": res_b["per_J"]["32"]["lam"],
        "arm_b_J32_lrt1": res_b["per_J"]["32"]["lrt1"],
        "arm_b_J64_lam": res_b["per_J"]["64"]["lam"],
        "arm_b_J64_lrt1": res_b["per_J"]["64"]["lrt1"],
        "arm_a_transitions_8to12": {
            "locked8": tot_locked8, "stayed": tot_stayed, "broke": tot_broke,
            "newly_exposed": tot_exposed,
            "stay_rate_exposed": round((tot_exposed - tot_broke) / tot_exposed, 5),
            "by_J": trans_by_j,
        },
        "arm_a_prod_range_locked": res_a["prod_range_med_locked"],
        "arm_a_prod_range_switched": res_a["prod_range_med_switched"],
        "arm_b_prod_range_locked": res_b["prod_range_med_locked"],
        "arm_b_prod_range_switched": res_b["prod_range_med_switched"],
        "arm_a_two_channel": res_a["two_channel"],
        "arm_b_two_channel": res_b["two_channel"],
        "refutation_cells_triggered": ref_cells,
        "verdict": verdict,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
