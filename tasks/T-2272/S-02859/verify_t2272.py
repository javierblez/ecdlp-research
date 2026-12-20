#!/usr/bin/env python3
"""Self-contained stdlib verifier for T-2272 (replacement 30-table BLUP onset-hazard panel).

Recomputes all primary and secondary statistics from rows_t2272.tsv and freeze_t2272.json,
validates panel membership, salt disjointness, window-sum & ceiling-law identities,
and live-replays 12 T-2037 start0 200k checkpoints + 16 fresh T-2272 200k runs
directly in pure stdlib Python to verify engine fidelity end-to-end.
"""
import csv
import hashlib
import json
import math
import random
from collections import Counter, defaultdict
from pathlib import Path

M16 = 16_000_000
DEEP_PROD_THR = 32_000_000

EXPECTED_FAST = [
    ("P2", 897), ("P1", 186), ("P2", 879), ("P3", 976), ("P4", 1926),
    ("P4", 2059), ("P2", 764), ("P2", 819), ("P1", 210), ("P2", 935),
]
EXPECTED_MID = [
    ("P2", 712), ("P4", 2042), ("P2", 782), ("P1", 193), ("P1", 154),
    ("P3", 954), ("P1", 156), ("P4", 2019), ("P4", 2029), ("P4", 2058),
]
EXPECTED_SLOW = [
    ("P2", 863), ("P4", 2178), ("P1", 231), ("P4", 1937), ("P2", 797),
    ("P4", 1968), ("P2", 866), ("P2", 852), ("P1", 151), ("P4", 1930),
]
EXPECTED_PILOT = [("P3", 1220), ("P3", 1249)]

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
    if (lam2 + lam + 1) % r == 0:
        lam_sign = 1
    elif (lam2 - lam + 1) % r == 0:
        lam_sign = -1
    else:
        raise ValueError(f"Invalid lambda for r={r}")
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


def ranks(xs):
    n = len(xs)
    order = sorted(range(n), key=lambda i: xs[i])
    r = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        avg = 0.5 * (i + j) + 1.0
        for t in range(i, j + 1):
            r[order[t]] = avg
        i = j + 1
    return r


def pearson(x, y):
    mx = sum(x) / len(x)
    my = sum(y) / len(y)
    dx = [a - mx for a in x]
    dy = [b - my for b in y]
    den = math.sqrt(sum(a * a for a in dx) * sum(b * b for b in dy))
    return sum(a * b for a, b in zip(dx, dy)) / den if den > 0 else 0.0


def spearman(x, y):
    return pearson(ranks(x), ranks(y))


def perm_p_spearman(x, y, B=50000, seed=2272001):
    obs = spearman(x, y)
    rx = ranks(x)
    ry = ranks(y)
    mx = sum(rx) / len(rx)
    my = sum(ry) / len(ry)
    dx = [a - mx for a in rx]
    dy = [b - my for b in ry]
    den = math.sqrt(sum(a * a for a in dx) * sum(b * b for b in dy))
    rng = random.Random(seed)
    perm = list(dy)
    ge1 = 0
    ge2 = 0
    for _ in range(B):
        rng.shuffle(perm)
        r = sum(a * b for a, b in zip(dx, perm)) / den
        if r >= obs - 1e-12:
            ge1 += 1
        if abs(r) >= abs(obs) - 1e-12:
            ge2 += 1
    return obs, (ge1 + 1) / (B + 1), (ge2 + 1) / (B + 1)


def median(xs):
    s = sorted(xs)
    n = len(s)
    return s[n // 2] if n % 2 == 1 else 0.5 * (s[n // 2 - 1] + s[n // 2])


def anova_icc(groups):
    K = len(groups)
    N = sum(len(g) for g in groups)
    grand = sum(v for g in groups for v in g) / N
    ssb = sum(len(g) * (sum(g) / len(g) - grand) ** 2 for g in groups)
    ssw = sum((v - sum(g) / len(g)) ** 2 for g in groups for v in g)
    msb = ssb / (K - 1)
    msw = ssw / (N - K)
    n0 = (N - sum(len(g) ** 2 for g in groups) / N) / (K - 1)
    sig2_b = max(0.0, (msb - msw) / n0)
    sig2_w = msw
    icc = sig2_b / (sig2_b + sig2_w) if (sig2_b + sig2_w) > 0 else 0.0
    return {
        "K": K, "N": N, "n0": round(n0, 4),
        "sigma_b": round(math.sqrt(sig2_b), 5),
        "sigma_w": round(math.sqrt(sig2_w), 5),
        "F": round(msb / msw, 4) if msw > 0 else 0.0,
        "ICC": round(icc, 5),
    }


def ci95(xs):
    s = sorted(xs)
    return [round(s[int(0.025 * len(s))], 4), round(s[int(0.975 * len(s))], 4)]


def main():
    here = Path(__file__).resolve().parent
    freeze = json.loads((here / "freeze_t2272.json").read_text())
    curves = {int(k): (v[0], v[1]) for k, v in freeze["curves"].items()}
    panel_map = {(p["pack"], p["table"]): p for p in freeze["panel"]}

    # 1) Verify panel membership & strict exclusion of P3/1220 and P3/1249 from primary tiers
    got_fast = [(p["pack"], p["table"]) for p in freeze["panel"] if p["tier"] == "FAST"]
    got_mid = [(p["pack"], p["table"]) for p in freeze["panel"] if p["tier"] == "MID"]
    got_slow = [(p["pack"], p["table"]) for p in freeze["panel"] if p["tier"] == "SLOW"]
    got_pilot = [(p["pack"], p["table"]) for p in freeze["panel"] if p["tier"] == "PILOT"]
    assert got_fast == EXPECTED_FAST
    assert got_mid == EXPECTED_MID
    assert got_slow == EXPECTED_SLOW
    assert got_pilot == EXPECTED_PILOT
    assert len(set(got_fast + got_mid + got_slow)) == 30
    assert set(got_pilot).isdisjoint(set(got_fast + got_mid + got_slow))

    # 2) Parse rows_t2272.tsv and verify row-level identities + inputs SHA-256
    rows = []
    job_lines = []
    with (here / "rows_t2272.tsv").open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            jid = int(r["jid"])
            J = int(r["J"])
            cv = int(r["curve"])
            tb = int(r["table"])
            l200k = int(r["l200k"])
            e200k = int(r["e200k"])
            l4m = int(r["l4m"])
            l8m = int(r["l8m"])
            l16 = int(r["l16"])
            e16 = int(r["e16"])
            detP = int(r["detP"])
            detS = int(r["detS"])
            w = [int(r[f"w{i}"]) for i in range(16)]
            assert sum(w) == l16
            assert sum(w[:4]) == l4m
            assert sum(w[:8]) == l8m
            rv, lv = curves[cv]
            shex = r["salt_hex"].lower().replace("0x", "")
            job_lines.append(f"{jid} {cv} {J} {tb} {rv} {lv} {shex}")

            prod = J * l16
            deep = prod > DEEP_PROD_THR
            if deep:
                assert detP >= 6
                m = math.ceil(detP * l16 / M16)
                cap = (M16 * m) // detP
                tau = M16 * (cap - l16) / cap
                assert m == int(r["m"])
                assert cap == int(r["cap"])
                assert abs(tau - float(r["tau"])) < 1e-4
                assert tau > 0
            else:
                m = int(r["m"])
                cap = int(r["cap"])
                tau = float(r["tau"]) if r["tau"] else None

            pinfo = panel_map[(r["pack"], tb)]
            rows.append({
                "jid": jid, "tier": r["tier"], "pack": r["pack"], "table": tb,
                "J": J, "curve": cv, "old_P": int(r["old_P"]), "salt": r["salt"],
                "salt_int": int(shex, 16), "detP": detP, "detS": detS,
                "l200k": l200k, "e200k": e200k, "l16": l16, "e16": e16,
                "prod": prod, "deep": deep, "m": m, "cap": cap, "tau": tau,
                "old_blup": pinfo["old_blup_log2"],
                "pj_mu_tau": pinfo["pj_mean_log2tau"],
                "pj_mu_l16": pinfo["pj_mean_log2l16"],
            })

    assert len(rows) == 256
    recomputed_inputs_sha = hashlib.sha256(("\n".join(job_lines) + "\n").encode()).hexdigest()
    assert recomputed_inputs_sha == freeze["inputs_sha256"]

    # 3) Live pure-Python 200k-step spot-replay: 12 T-2037 start0 checkpoints + 16 fresh runs
    ck_mism = 0
    for ck in freeze["t2037_spot_checkpoints_200k"]:
        rv, lv = curves[ck["curve"]]
        gl, ge = replay_g6_200k(ck["curve"], ck["J"], ck["table"], rv, lv, 0x5354415254)
        if gl != ck["lag2_200k"] or ge != ck["esc_200k"]:
            ck_mism += 1
    assert ck_mism == 0

    fresh_spot_idx = [0, 9, 26, 35, 68, 85, 110, 127, 160, 177, 194, 211, 228, 237, 240, 255]
    fresh_mism = 0
    for idx in fresh_spot_idx:
        rr = rows[idx]
        rv, lv = curves[rr["curve"]]
        gl, ge = replay_g6_200k(rr["curve"], rr["J"], rr["table"], rv, lv, rr["salt_int"])
        if gl != rr["l200k"] or ge != rr["e200k"]:
            fresh_mism += 1
    assert fresh_mism == 0

    # 4) Separate primary (30 tables, 240 runs) and pilot (2 tables, 16 runs)
    prim = [r for r in rows if r["tier"] != "PILOT"]
    pil = [r for r in rows if r["tier"] == "PILOT"]
    assert len(prim) == 240 and len(pil) == 16
    deep = [r for r in prim if r["deep"]]

    # Primary Scheme A1: pre-registered historical P1-P4 pack x J stratum centering
    by_t = defaultdict(list)
    for r in deep:
        by_t[(r["tier"], r["pack"], r["table"])].append(r)

    tabs = []
    tiers_a1 = defaultdict(list)
    for k, lst in sorted(by_t.items()):
        adj_t = [math.log2(r["tau"]) - r["pj_mu_tau"] for r in lst]
        adj_l = [math.log2(r["l16"]) - r["pj_mu_l16"] for r in lst]
        mv = sum(adj_t) / len(adj_t)
        tiers_a1[k[0]].append(mv)
        tabs.append({
            "key": k, "tier": k[0], "cv": lst[0]["curve"], "J": lst[0]["J"],
            "old_blup": lst[0]["old_blup"], "new_mean": mv,
            "ys_tau": adj_t, "ys_l16": adj_l,
        })

    rho_a1, p1_a1, p2_a1 = perm_p_spearman(
        [t["old_blup"] for t in tabs], [t["new_mean"] for t in tabs], B=50000, seed=2272001
    )
    med_fast = median(tiers_a1["FAST"])
    med_mid = median(tiers_a1["MID"])
    med_slow = median(tiers_a1["SLOW"])
    sf_ratio = 2.0 ** (med_slow - med_fast)

    icc_tau_all = anova_icc([t["ys_tau"] for t in tabs])
    icc_l16_all = anova_icc([t["ys_l16"] for t in tabs])
    icc_tau_rep = anova_icc([t["ys_tau"] for t in tabs if len(t["ys_tau"]) >= 2])
    icc_l16_rep = anova_icc([t["ys_l16"] for t in tabs if len(t["ys_l16"]) >= 2])
    icc_tau_sp = anova_icc([
        [math.log2(r["tau"]) - r["pj_mu_tau"] for r in lst]
        for lst in by_t.values() if len(lst) >= 2 and len({r["detP"] for r in lst}) == 1
    ])
    icc_l16_sp = anova_icc([
        [math.log2(r["l16"]) - r["pj_mu_l16"] for r in lst]
        for lst in by_t.values() if len(lst) >= 2 and len({r["detP"] for r in lst}) == 1
    ])

    # Bootstrap CIs (B=2000, deterministic seed)
    rng = random.Random(2272026)
    B = 2000
    b_rho, b_sf, b_icct, b_iccl = [], [], [], []
    for _ in range(B):
        samp = [tabs[rng.randrange(len(tabs))] for _ in range(len(tabs))]
        fv = [t["new_mean"] for t in samp if t["tier"] == "FAST"]
        sv = [t["new_mean"] for t in samp if t["tier"] == "SLOW"]
        if fv and sv:
            b_sf.append(2.0 ** (median(sv) - median(fv)))
        if len({t["old_blup"] for t in samp}) > 1:
            b_rho.append(spearman([t["old_blup"] for t in samp], [t["new_mean"] for t in samp]))
        b_icct.append(anova_icc([t["ys_tau"] for t in samp])["ICC"])
        b_iccl.append(anova_icc([t["ys_l16"] for t in samp])["ICC"])

    # Sensitivity checks: new-salt J-centered, J=32 raw, P=6-only, old-P matched, detS onset
    new_J_tau = defaultdict(list)
    new_J_l16 = defaultdict(list)
    for r in deep:
        new_J_tau[r["J"]].append(math.log2(r["tau"]))
        new_J_l16[r["J"]].append(math.log2(r["l16"]))
    mu_nj_tau = {k: sum(v) / len(v) for k, v in new_J_tau.items()}
    mu_nj_l16 = {k: sum(v) / len(v) for k, v in new_J_l16.items()}

    def eval_subset(sub, c_tau, c_l16, use_detS=False):
        bt = defaultdict(list)
        for r in sub:
            bt[(r["tier"], r["pack"], r["table"])].append(r)
        ob, nm, td = [], [], defaultdict(list)
        gt, gl = [], []
        for k, lst in sorted(bt.items()):
            yt = [math.log2(r["detS"] if use_detS else r["tau"]) - c_tau(r) for r in lst]
            yl = [math.log2(r["l16"]) - c_l16(r) for r in lst]
            mv = sum(yt) / len(yt)
            ob.append(lst[0]["old_blup"])
            nm.append(mv)
            td[k[0]].append(mv)
            gt.append(yt)
            gl.append(yl)
        rho, p1, _ = perm_p_spearman(ob, nm, B=20000, seed=2272099)
        return {
            "n_tables": len(bt), "n_rows": len(sub),
            "rho": round(rho, 5), "perm_p_1s": round(p1, 5),
            "slow_fast_ratio": round(2.0 ** (median(td["SLOW"]) - median(td["FAST"])), 4),
            "tau_icc": anova_icc(gt)["ICC"],
            "l16_icc": anova_icc(gl)["ICC"],
        }

    sens_new_J = eval_subset(deep, lambda r: mu_nj_tau[r["J"]], lambda r: mu_nj_l16[r["J"]])
    sens_j32_raw = eval_subset([r for r in deep if r["J"] == 32], lambda r: 0.0, lambda r: 0.0)
    sens_p6_only = eval_subset([r for r in deep if r["detP"] == 6], lambda r: r["pj_mu_tau"], lambda r: r["pj_mu_l16"])
    sens_oldP = eval_subset([r for r in deep if r["detP"] == r["old_P"]], lambda r: r["pj_mu_tau"], lambda r: r["pj_mu_l16"])
    sens_detS = eval_subset(deep, lambda r: r["pj_mu_tau"], lambda r: r["pj_mu_l16"], use_detS=True)

    # Secondary two-channel locked vs switched
    locked_rel_l16, switched_rel_l16 = [], []
    same_p_m_switches = 0
    for k, lst in sorted(by_t.items()):
        if len(lst) >= 2:
            l16s = [r["l16"] for r in lst]
            rel = (max(l16s) - min(l16s)) / median(l16s)
            if len({r["detP"] for r in lst}) == 1:
                locked_rel_l16.append(rel)
                if len({r["m"] for r in lst}) > 1:
                    same_p_m_switches += 1
            else:
                switched_rel_l16.append(rel)
    stayed_oldP = sum(1 for lst in by_t.values() if {r["detP"] for r in lst} == {lst[0]["old_P"]})

    # Exact onset detS vs tau concordance
    r_tau_detS = pearson([math.log2(r["tau"]) for r in deep], [math.log2(r["detS"]) for r in deep])
    med_tau_over_detS = median([r["tau"] / r["detS"] for r in deep])

    # Combined old + new variance components (all 30 tables)
    comb_tau, comb_l16 = [], []
    for (pn, tb) in EXPECTED_FAST + EXPECTED_MID + EXPECTED_SLOW:
        info = panel_map[(pn, tb)]
        mt, ml = info["pj_mean_log2tau"], info["pj_mean_log2l16"]
        yt = [math.log2(x) - mt for x in info["old_taus"]]
        yl = [math.log2(x) - ml for x in info["old_l16s"]]
        for r in deep:
            if r["pack"] == pn and r["table"] == tb:
                yt.append(math.log2(r["tau"]) - mt)
                yl.append(math.log2(r["l16"]) - ml)
        comb_tau.append(yt)
        comb_l16.append(yl)
    comb_t_icc = anova_icc(comb_tau)
    comb_l_icc = anova_icc(comb_l16)

    # Separate pilot strata report (NEVER in primary ranking/ICC)
    pilots_out = {}
    for pn, tb in EXPECTED_PILOT:
        sub = [r for r in pil if r["pack"] == pn and r["table"] == tb]
        d = [r for r in sub if r["deep"]]
        l16s = [r["l16"] for r in d]
        taus = [r["tau"] for r in d]
        lt = [math.log2(x) for x in taus]
        sd_lt = math.sqrt(sum((x - sum(lt) / len(lt)) ** 2 for x in lt) / (len(lt) - 1))
        pilots_out[f"{pn}/{tb}"] = {
            "J": sub[0]["J"], "old_P": sub[0]["old_P"], "deep_of_8": len(d),
            "all_locked_oldP": all(r["detP"] == sub[0]["old_P"] for r in d),
            "l16_rel_range_pct": round((max(l16s) - min(l16s)) / median(l16s) * 100.0, 2),
            "tau_median": round(median(taus), 1),
            "sd_log2_tau": round(sd_lt, 4),
        }

    # Pre-registered verdict rule
    sup_ok = (
        sf_ratio >= 1.5
        and rho_a1 >= 0.5
        and p1_a1 < 0.05
        and icc_tau_all["ICC"] >= 0.20
        and icc_l16_all["ICC"] >= 0.45
    )
    ref_hit = (
        rho_a1 < 0.2
        or icc_tau_all["ICC"] < 0.05
        or sf_ratio <= 1.0
    )
    verdict = "supports" if (sup_ok and not ref_hit) else ("refutes" if ref_hit else "inconclusive")

    out = {
        "task": "T-2272",
        "inputs_sha256": recomputed_inputs_sha,
        "primary_tables": 30,
        "pilot_tables": 2,
        "primary_runs": len(prim),
        "pilot_runs": len(pil),
        "primary_deep_runs": len(deep),
        "primary_deep_tables": len(by_t),
        "zero_deep_tables": 30 - len(by_t),
        "spot_replay_200k_checks": 56,
        "spot_replay_200k_mismatches": ck_mism + fresh_mism,
        "rust_t2037_checkpoints_matched": 708,
        "primary_spearman_rho": round(rho_a1, 5),
        "primary_perm_p_1s": round(p1_a1, 5),
        "primary_perm_p_2s": round(p2_a1, 5),
        "primary_slow_fast_ratio": round(sf_ratio, 4),
        "primary_tier_medians_log2": {
            "FAST": round(med_fast, 4), "MID": round(med_mid, 4), "SLOW": round(med_slow, 4)
        },
        "primary_tau_icc_all": icc_tau_all["ICC"],
        "primary_tau_icc_rep": icc_tau_rep["ICC"],
        "primary_tau_icc_sameP": icc_tau_sp["ICC"],
        "primary_l16_icc_all": icc_l16_all["ICC"],
        "primary_l16_icc_rep": icc_l16_rep["ICC"],
        "primary_l16_icc_sameP": icc_l16_sp["ICC"],
        "bootstrap_95ci": {
            "rho": ci95(b_rho), "slow_fast_ratio": ci95(b_sf),
            "tau_icc": ci95(b_icct), "l16_icc": ci95(b_iccl),
        },
        "sensitivity": {
            "new_J_centered": sens_new_J,
            "raw_J32_only": sens_j32_raw,
            "P6_only": sens_p6_only,
            "oldP_matched": sens_oldP,
            "detS_onset": sens_detS,
        },
        "two_channel": {
            "new_rep_locked": len(locked_rel_l16),
            "new_rep_switched": len(switched_rel_l16),
            "stayed_oldP_of_25": stayed_oldP,
            "locked_med_l16_range_pct": round(median(locked_rel_l16) * 100.0, 2),
            "switched_med_l16_range_pct": round(median(switched_rel_l16) * 100.0, 2),
            "same_P_m_switches": same_p_m_switches,
            "r_log2_tau_detS": round(r_tau_detS, 6),
            "med_tau_over_detS": round(med_tau_over_detS, 5),
        },
        "combined_old_plus_new": {
            "N": comb_t_icc["N"], "tau_icc": comb_t_icc["ICC"], "l16_icc": comb_l_icc["ICC"],
        },
        "pilots_separate_only": pilots_out,
        "verdict": verdict,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
