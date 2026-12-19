#!/usr/bin/env python3
"""
Pure-stdlib independent verifier for T-1862:
  J=64 lag-10 and lag-12 EC cell (negation-map DP-rho on 10 fresh certified
  40-bit j=0 supersingular curves, W=16, DB=8, 300,000 verified solves).
"""
import json
import math
import random
import statistics
import sys
import time
from pathlib import Path

BASE = Path(__file__).resolve().parent
M64 = (1 << 64) - 1
S2401_USED_C = {515, 599, 1643, 2099, 2783, 7763, 7799, 8555, 12515, 14879}
# Verified J=32 baseline counts from S-02401 (T-1838)
S2401_EV = {1: 332355443, 2: 4947666, 3: 294038, 4: 28758, 5: 3742, 6: 594}
S2401_EL = {1: 21270443193, 2: 20597436950, 3: 19945470343, 4: 19314127286, 5: 18702763289, 6: 18110745442}
# Verified exact iid clean-window ratios at J=64 from S-02435 (T-1895) for k=2..5
S2435_RHO64 = {2: 0.984375, 3: 0.959381103515625, 4: 0.9261, 5: 0.8868}


# --- 1. Exact enumeration of interval-indecomposable pairings for k=1..6 ---

def count_indecomposable_pairings(k: int) -> int:
    """Count pairings of {0..2k-1} with no proper contiguous even-length closed subsegment."""
    n = 2 * k
    partner = [-1] * n
    count = 0

    def dfs(i: int):
        nonlocal count
        while i < n and partner[i] != -1:
            i += 1
        if i == n:
            # Check no proper contiguous even-length subsegment [a, b) is closed
            for a in range(n):
                mx = -1
                mn = n
                for b in range(a, n):
                    p = partner[b]
                    if p < mn:
                        mn = p
                    if p > mx:
                        mx = p
                    length = b - a + 1
                    if length < n and (length & 1) == 0 and mn >= a and mx <= b:
                        return
            count += 1
            return
        for j in range(i + 1, n):
            if partner[j] == -1:
                partner[i] = j
                partner[j] = i
                dfs(i + 1)
                partner[i] = -1
                partner[j] = -1

    dfs(0)
    return count


# --- 2. Deterministic primality & EC arithmetic on j=0 curves ---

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
        if a >= n:
            continue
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


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(P, k: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


# --- 3. SplitMix64 & pure-Python reference negation-map walk for live audit ---

def sm64_mix(x: int) -> int:
    x = ((x ^ (x >> 30)) * 0xbf58476d1ce4e5b9) & M64
    x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & M64
    return (x ^ (x >> 31)) & M64


def make_session_seed(J: int, cid: int, sid: int) -> int:
    h = 0x543138363247454D
    h = sm64_mix(h ^ J)
    h = sm64_mix(h ^ ((cid * 0x9e3779b97f4a7c15) & M64))
    h = sm64_mix(h ^ ((sid * 0xbf58476d1ce4e5b9) & M64))
    return h


def expected_secret_n(J: int, cid: int, sid: int, r: int) -> int:
    st = (make_session_seed(J, cid, sid) + 0x9e3779b97f4a7c15) & M64
    return 1 + (sm64_mix(st) % (r - 1))


def run_reference_audit_trace(curve, J: int, cid: int, sid: int, n_rounds: int):
    _c, p, _b, r, P = curve
    st = make_session_seed(J, cid, sid)

    def nxt():
        nonlocal st
        st = (st + 0x9e3779b97f4a7c15) & M64
        return sm64_mix(st)

    def canon(pt, a, b):
        x, y = pt
        if y & 1:
            y = p - y
            a = 0 if a == 0 else r - a
            b = 0 if b == 0 else r - b
        return (x, y), a, b

    secret_n = 1 + (nxt() % (r - 1))
    Q = ec_mul(P, secret_n, p)
    G = []
    for _ in range(J):
        while True:
            a = nxt() % r
            b = nxt() % r
            pt = ec_add(ec_mul(P, a, p), ec_mul(Q, b, p), p)
            if pt is not None:
                G.append(canon(pt, a, b))
                break
    Rpool = []
    for _ in range(256):
        while True:
            a = nxt() % r
            b = nxt() % r
            pt = ec_add(ec_mul(P, a, p), ec_mul(Q, b, p), p)
            if pt is not None:
                Rpool.append(canon(pt, a, b))
                break
    walkers = []
    for _ in range(16):
        while True:
            a = nxt() % r
            b = nxt() % r
            pt = ec_add(ec_mul(P, a, p), ec_mul(Q, b, p), p)
            if pt is not None:
                pt, a, b = canon(pt, a, b)
                hx = [0] * 16
                hx[0] = pt[0]
                walkers.append([pt, a, b, 0, hx])
                break

    jmask = J - 1
    steps = 0
    restarts = 0
    depth_cnt = [0] * 13
    events = [0] * 13

    for _ in range(n_rounds):
        for w in range(16):
            pt, wa, wb, d, hx = walkers[w]
            j = (pt[0] >> 8) & jmask
            Gpt, Ga, Gb = G[j]
            Z = ec_add(pt, Gpt, p)
            a3 = (wa + Ga) % r
            b3 = (wb + Gb) % r
            steps += 1
            if Z is None:
                q = nxt() & 255
                Rpt, Ra, Rb = Rpool[q]
                hx[0] = Rpt[0]
                walkers[w] = [Rpt, Ra, Rb, 0, hx]
                restarts += 1
                continue
            Z, a3, b3 = canon(Z, a3, b3)
            d += 1
            maxL = 12 if d > 12 else d
            depth_cnt[maxL] += 1
            hit = 0
            for L in range(1, maxL + 1):
                if Z[0] == hx[(d - L) & 15]:
                    hit = L
                    break
            if hit:
                events[hit] += 1
                restarts += 1
                q = nxt() & 255
                Rpt, Ra, Rb = Rpool[q]
                RZ = ec_add(Z, Rpt, p)
                ra = (a3 + Ra) % r
                rb = (b3 + Rb) % r
                if RZ is None:
                    Rpt2, Ra2, Rb2 = Rpool[(q + 1) & 255]
                    Z, a3, b3 = Rpt2, Ra2, Rb2
                else:
                    Z, a3, b3 = canon(RZ, ra, rb)
                d = 0
                hx[0] = Z[0]
            else:
                hx[d & 15] = Z[0]
            walkers[w] = [Z, a3, b3, d, hx]

    xsum = 0
    for w in range(16):
        xsum ^= sm64_mix(walkers[w][0][0] ^ w)
    elig = [0] * 13
    suf = 0
    for L in range(12, 0, -1):
        suf += depth_cnt[L]
        elig[L] = suf
    return (secret_n, steps, restarts, events[2], events[4], elig[2], elig[12], xsum)


# --- 4. Exact Garwood Poisson CIs & statistical utilities ---

def poisson_cdf(k: int, lam: float) -> float:
    if lam <= 0.0:
        return 1.0
    log_lam = math.log(lam)
    max_t = min(k, int(lam))
    log_peak = max_t * log_lam - lam - math.lgamma(max_t + 1)
    s = 1.0
    term = 1.0
    for j in range(max_t - 1, -1, -1):
        term *= (j + 1) / lam
        s += term
        if term < 1e-16 * s:
            break
    term = 1.0
    for j in range(max_t + 1, k + 1):
        term *= lam / j
        s += term
        if term < 1e-16 * s:
            break
    return min(1.0, max(0.0, s * math.exp(log_peak)))


def garwood_ci95(k: int):
    if k > 2000:
        z = 1.959963984540054
        df_lo = 2.0 * k
        lo = 0.5 * df_lo * (1.0 - 2.0 / (9.0 * df_lo) - z * math.sqrt(2.0 / (9.0 * df_lo))) ** 3
        df_hi = 2.0 * (k + 1)
        hi = 0.5 * df_hi * (1.0 - 2.0 / (9.0 * df_hi) + z * math.sqrt(2.0 / (9.0 * df_hi))) ** 3
        return lo, hi
    if k == 0:
        lo = 0.0
    else:
        a, b = 0.0, float(k)
        for _ in range(80):
            m = 0.5 * (a + b)
            if poisson_cdf(k - 1, m) > 0.975:
                a = m
            else:
                b = m
        lo = 0.5 * (a + b)
    a, b = float(k), max(10.0, float(k) + 8.0 * math.sqrt(k + 1))
    while poisson_cdf(k, b) > 0.025:
        b *= 2.0
    for _ in range(80):
        m = 0.5 * (a + b)
        if poisson_cdf(k, m) > 0.025:
            a = m
        else:
            b = m
    return lo, 0.5 * (a + b)


def percentile(vals, q: float) -> float:
    n = len(vals)
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = min(n - 1, lo + 1)
    frac = pos - lo
    return vals[lo] * (1.0 - frac) + vals[hi] * frac


def load_agg(path: Path):
    rows = []
    for ln in path.read_text().strip().splitlines()[1:]:
        vals = list(map(int, ln.split()))
        rows.append({
            "cid": vals[0], "attempted": vals[1], "verified": vals[2], "censored": vals[3],
            "normal_additions": vals[4], "restarts": vals[5],
            "events": [0] + vals[6:18],
            "eligible": [0] + vals[18:30],
        })
    return rows


def main():
    t0 = time.time()
    write_results = "--write-results" in sys.argv

    # 1. Exact pairing enumeration k=1..6
    N_enum = [count_indecomposable_pairings(k) for k in range(1, 7)]
    assert N_enum == [1, 1, 4, 27, 248, 2830], f"Unexpected N_enum: {N_enum}"
    c_pred = {k: N_enum[k - 1] / (2 ** (k - 1)) for k in range(1, 7)}
    assert c_pred == {1: 1.0, 2: 0.5, 3: 1.0, 4: 3.375, 5: 15.5, 6: 88.4375}

    # 2. Independently certify all 10 fresh 40-bit j=0 supersingular curves
    curves = {}
    two40 = 1 << 40
    for ln in (BASE / "curves_t1862.txt").read_text().splitlines():
        if not ln.strip() or ln.startswith("#"):
            continue
        cid, c, p, b, r, px, py = map(int, ln.split())
        assert p == two40 - c and p.bit_length() == 40
        assert c not in S2401_USED_C
        assert is_prime(p) and p % 3 == 2 and (p + 1) == 6 * r and is_prime(r)
        assert 0 < b < p
        assert (py * py - (pow(px, 3, p) + b)) % p == 0
        assert ec_mul((px, py), r, p) is None
        curves[cid] = (c, p, b, r, (px, py))
    assert len(curves) == 10

    # 3. Verify 100 J=64 + 100 J=32 scalar witness sessions ([cand_n]P == Q & exact secret_n)
    def check_witnesses(path: Path, J: int) -> int:
        cnt = 0
        for ln in path.read_text().strip().splitlines()[1:]:
            vals = list(map(int, ln.split()))
            cid, sid, solved, secret_n, cand_n = vals[:5]
            _c, p, _b, r, P = curves[cid]
            assert expected_secret_n(J, cid, sid, r) == secret_n
            assert solved == 1 and cand_n == secret_n
            Q = ec_mul(P, secret_n, p)
            assert ec_mul(P, cand_n, p) == Q
            cnt += 1
        return cnt

    wit64 = check_witnesses(BASE / "witnesses_j64.tsv", 64)
    wit32 = check_witnesses(BASE / "witnesses_j32.tsv", 32)
    assert wit64 == 100 and wit32 == 100

    # 4. Live re-execution of all 6 deterministic 200-round (3,200-step) audit traces
    audit_matched = 0
    for ln in (BASE / "audit_t1862.tsv").read_text().strip().splitlines()[1:]:
        cid, J, sid, rounds, secret, steps, restarts, ev2, ev4, el2, el12, xhash = map(int, ln.split())
        got = run_reference_audit_trace(curves[cid], J, cid, sid, rounds)
        assert got == (secret, steps, restarts, ev2, ev4, el2, el12, xhash), f"Audit mismatch {got}"
        audit_matched += 1
    assert audit_matched == 6

    # 5. Recompute J=64 primary spectrum and J=32 calibration spectrum
    agg64 = load_agg(BASE / "agg_j64.tsv")
    agg32 = load_agg(BASE / "agg_j32_cal.tsv")
    assert len(agg64) == 10 and len(agg32) == 10

    def analyze_agg(rows, J: int, B_boot: int, seed: int):
        tot_att = sum(x["attempted"] for x in rows)
        tot_ver = sum(x["verified"] for x in rows)
        tot_cen = sum(x["censored"] for x in rows)
        tot_norm = sum(x["normal_additions"] for x in rows)
        tot_rst = sum(x["restarts"] for x in rows)
        odd_ev = [sum(x["events"][L] for x in rows) for L in (1, 3, 5, 7, 9, 11)]
        odd_el = [sum(x["eligible"][L] for x in rows) for L in (1, 3, 5, 7, 9, 11)]
        rng = random.Random(seed)
        spectrum = []
        for k in range(1, 7):
            L = 2 * k
            ev = sum(x["events"][L] for x in rows)
            el = sum(x["eligible"][L] for x in rows)
            scale = 2.0 * (J ** k)
            ck = scale * ev / el
            lo_e, hi_e = garwood_ci95(ev)
            p_lo, p_hi = scale * lo_e / el, scale * hi_e / el
            r_val = ck / c_pred[k]
            r_p_lo, r_p_hi = p_lo / c_pred[k], p_hi / c_pred[k]
            bs = []
            for _ in range(B_boot):
                idxs = [rng.randrange(10) for _ in range(10)]
                sev = sum(rows[i]["events"][L] for i in idxs)
                sel = sum(rows[i]["eligible"][L] for i in idxs)
                bs.append(scale * sev / sel)
            bs.sort()
            c_lo, c_hi = percentile(bs, 0.025), percentile(bs, 0.975)
            r_c_lo, r_c_hi = c_lo / c_pred[k], c_hi / c_pred[k]

            # Comparison vs S-02401 J=32
            ev32, el32 = S2401_EV[k], S2401_EL[k]
            ck32 = 2.0 * (32 ** k) * ev32 / el32
            r32 = ck32 / c_pred[k]
            z_vs_32 = math.log(ck / ck32) / math.sqrt(1.0 / ev + 1.0 / ev32) if ev > 0 else 0.0
            p1_vs_32 = 0.5 * math.erfc(z_vs_32 / math.sqrt(2.0))
            def_rat = (1.0 - r32) / (1.0 - r_val) if r_val < 1.0 and r32 < 1.0 else None
            log_def_rat = math.log(r32) / math.log(r_val) if 0.0 < r_val < 1.0 and 0.0 < r32 < 1.0 else None

            # Per-curve homogeneity chi2 for k >= 4
            exp_curve = [ev * (x["eligible"][L] / el) for x in rows]
            hom_chi2 = sum((x["events"][L] - mu) ** 2 / mu for x, mu in zip(rows, exp_curve) if mu > 0)

            spectrum.append({
                "k": k, "lag": L, "events": ev, "eligible": el,
                "pred_c": c_pred[k],
                "c_k": round(ck, 6),
                "poisson_rel_err": round(1.0 / math.sqrt(ev), 6) if ev > 0 else None,
                "c_poisson_ci95": [round(p_lo, 6), round(p_hi, 6)],
                "c_cluster_ci95": [round(c_lo, 6), round(c_hi, 6)],
                "ratio": round(r_val, 6),
                "ratio_poisson_ci95": [round(r_p_lo, 6), round(r_p_hi, 6)],
                "ratio_cluster_ci95": [round(r_c_lo, 6), round(r_c_hi, 6)],
                "j32_s2401_c": round(ck32, 6),
                "j32_s2401_ratio": round(r32, 6),
                "z_log_vs_j32": round(z_vs_32, 4),
                "p_one_sided_gt_j32": round(p1_vs_32, 6),
                "deficit_ratio_32_over_64": round(def_rat, 4) if def_rat is not None else None,
                "log_deficit_ratio_32_over_64": round(log_def_rat, 4) if log_def_rat is not None else None,
                "curve_homogeneity_chi2_df9": round(hom_chi2, 3),
            })
        return {
            "J": J,
            "attempted": tot_att,
            "verified": tot_ver,
            "censored": tot_cen,
            "normal_additions": tot_norm,
            "restarts": tot_rst,
            "total_additions": tot_norm + tot_rst,
            "normal_adds_per_solve": round(tot_norm / tot_ver, 1),
            "odd_lag_events": odd_ev,
            "odd_lag_eligible": odd_el,
            "spectrum": spectrum,
        }

    res64 = analyze_agg(agg64, 64, 5000, 20261862)
    res32 = analyze_agg(agg32, 32, 2000, 20261832)

    # 6. Quantitative O(1/J) scaling checks across k=2..6 (J=64 vs S-02401 J=32)
    # Test H_lin: 1 - R64 = 0.5*(1 - R32), and H_exp: log(R64) = 0.5*log(R32)
    chi2_lin = 0.0
    chi2_exp = 0.0
    chi2_iid_cond = 0.0
    for row in res64["spectrum"]:
        k = row["k"]
        if k == 1:
            continue
        r64 = row["ratio"]
        r32 = row["j32_s2401_ratio"]
        ev64 = row["events"]
        ev32 = S2401_EV[k]
        # Variance of R64 and R32
        var_r64 = (r64 ** 2) / ev64
        var_r32 = (r32 ** 2) / ev32
        # H_lin: diff = R64 - (0.5 + 0.5*R32)
        diff_lin = r64 - (0.5 + 0.5 * r32)
        chi2_lin += (diff_lin ** 2) / (var_r64 + 0.25 * var_r32)
        # H_exp: diff_log = log(R64) - 0.5*log(R32)
        diff_exp = math.log(r64) - 0.5 * math.log(r32)
        chi2_exp += (diff_exp ** 2) / (1.0 / ev64 + 0.25 / ev32)
        # Zero-parameter conditioned iid formula for k=2..5: rho_clean(k,64) / (1 - 1/128)^(2k-3)
        if k in S2435_RHO64:
            pred_cond = S2435_RHO64[k] / ((1.0 - 1.0 / 128.0) ** (2 * k - 3))
            chi2_iid_cond += ((r64 - pred_cond) ** 2) / var_r64

    per_curve_summary = []
    for x in agg64:
        c5 = 2.0 * (64 ** 5) * x["events"][10] / x["eligible"][10]
        c6 = 2.0 * (64 ** 6) * x["events"][12] / x["eligible"][12]
        per_curve_summary.append({
            "cid": x["cid"], "verified": x["verified"], "normal_additions": x["normal_additions"],
            "ev10": x["events"][10], "el10": x["eligible"][10], "c5": round(c5, 4), "ratio5": round(c5 / 15.5, 4),
            "ev12": x["events"][12], "el12": x["eligible"][12], "c6": round(c6, 4), "ratio6": round(c6 / 88.4375, 4),
        })

    results = {
        "task": "T-1862",
        "outcome": "completed",
        "pre_registered_prediction": {
            "ratio5_gt_j32": 0.8663,
            "ratio6_gt_j32": 0.7964,
            "o_inv_j_halving_ratio5": 0.9332,
            "o_inv_j_halving_c5": 14.464,
            "o_inv_j_halving_ratio6": 0.8982,
            "o_inv_j_halving_c6": 79.435,
            "conditioned_iid_zero_param_ratios_k2_to_5": {
                str(k): round(S2435_RHO64[k] / ((1.0 - 1.0 / 128.0) ** (2 * k - 3)), 5) for k in (2, 3, 4, 5)
            },
        },
        "indecomposable_pairings_N": N_enum,
        "curves_certified": 10,
        "witnesses_j64_verified": wit64,
        "witnesses_j32_verified": wit32,
        "audit_traces_live_matched": audit_matched,
        "j64_primary": res64,
        "j32_calibration": res32,
        "scaling_tests_k2_to_6": {
            "chi2_linear_deficit_halving_df5": round(chi2_lin, 4),
            "chi2_exp_log_halving_df5": round(chi2_exp, 4),
            "chi2_conditioned_iid_zero_param_k2_to_5_df4": round(chi2_iid_cond, 4),
        },
        "per_curve_j64": per_curve_summary,
    }

    res_path = BASE / "results_t1862.json"
    if write_results:
        res_path.write_text(json.dumps(results, indent=2) + "\n")
    elif res_path.exists():
        shipped = json.loads(res_path.read_text())
        assert shipped["j64_primary"]["verified"] == res64["verified"]
        for a, b in zip(shipped["j64_primary"]["spectrum"], res64["spectrum"]):
            assert abs(a["c_k"] - b["c_k"]) < 1e-5
            assert abs(a["ratio"] - b["ratio"]) < 1e-5

    sp = {r["k"]: r for r in res64["spectrum"]}
    elapsed = time.time() - t0
    compact = {
        "ok": True,
        "task": "T-1862",
        "outcome": "completed",
        "N_enum": N_enum,
        "curves_certified": 10,
        "witnesses_verified": wit64 + wit32,
        "audit_traces_matched": audit_matched,
        "j64_verified_solves": res64["verified"],
        "j64_censored": res64["censored"],
        "j64_normal_additions": res64["normal_additions"],
        "j32_cal_verified_solves": res32["verified"],
        "lag10_events": sp[5]["events"],
        "lag10_eligible": sp[5]["eligible"],
        "c5": sp[5]["c_k"],
        "c5_poisson_ci95": sp[5]["c_poisson_ci95"],
        "c5_cluster_ci95": sp[5]["c_cluster_ci95"],
        "ratio5": sp[5]["ratio"],
        "ratio5_gt_j32": sp[5]["ratio"] > 0.8663,
        "ratio5_ci_lo_gt_j32": sp[5]["ratio_poisson_ci95"][0] > 0.8663 and sp[5]["ratio_cluster_ci95"][0] > 0.8663,
        "lag12_events": sp[6]["events"],
        "lag12_eligible": sp[6]["eligible"],
        "c6": sp[6]["c_k"],
        "c6_poisson_ci95": sp[6]["c_poisson_ci95"],
        "c6_cluster_ci95": sp[6]["c_cluster_ci95"],
        "ratio6": sp[6]["ratio"],
        "ratio6_gt_j32": sp[6]["ratio"] > 0.7964,
        "ratios_k1_to_6": [sp[k]["ratio"] for k in range(1, 7)],
        "odd_lag_events_total": sum(res64["odd_lag_events"]),
        "chi2_exp_log_halving_df5": round(chi2_exp, 4),
        "elapsed_s": round(elapsed, 2),
    }
    print(json.dumps(compact, sort_keys=True))


if __name__ == "__main__":
    main()
