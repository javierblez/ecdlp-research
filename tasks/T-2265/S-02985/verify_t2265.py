#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2265 (Focused T-2258 Arm A):
Extend original T-2219 blocks (3040..3439) from 8 salts (223..230) to 12 salts
by adding 4 fresh salts (243..246) and test whether J8/J32 latent locking collapses.

Rebuilds all 400 complete 12-salt per-table sequences from packed data_pack_2265.b85,
fits per-J M0 (iid), M1 (latent-lock mixture lambda), and M2 (Dirichlet-multinomial alpha),
computes LRT/AIC, lock fractions, c=2/c>=3 conditional excess, 6-salt split-half & curve CIs,
8->12 salt same-table locked-to-switched transitions, drop-one-salt/curve/table lambda stability,
comparison to T-2219 (8-salt) and T-2239 (12-salt), and explicit pre-registered verdict.
"""
import base64
import collections
import hashlib
import json
import lzma
import math
import random
import time
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "data_pack_2265.b85"
SEED = 22652026
B_BOOT = 2000


def pct(vals, q):
    s = sorted(vals)
    pos = (len(s) - 1) * q
    lo = int(pos)
    hi = math.ceil(pos)
    return s[lo] if lo == hi else s[lo] + (s[hi] - s[lo]) * (pos - lo)


def fit_models(seqs, p_marg, fit_m2=True):
    if not seqs:
        return {
            "ll0": 0.0, "m1_ll": 0.0, "m1_lambda": 0.0, "m1_lrt": 0.0,
            "m2_ll": 0.0, "m2_alpha": 0.0, "m2_lrt": 0.0,
            "aic_m0": 0.0, "aic_m1": 0.0, "aic_m2": 0.0, "delta_aic_m1_m2": 0.0,
        }

    ll0 = sum(math.log(p_marg[x]) for s in seqs for x in s)
    seq_terms = []
    for s in seqs:
        p_ind = 1.0
        for x in s:
            p_ind *= p_marg[x]
        p_lock = p_marg[s[0]] if len(set(s)) == 1 else 0.0
        seq_terms.append((p_lock, p_ind))

    def ll_m1(lam):
        tot = 0.0
        for p_lock, p_ind in seq_terms:
            mix = lam * p_lock + (1.0 - lam) * p_ind
            if mix <= 0.0:
                return -1e99
            tot += math.log(mix)
        return tot

    best_m1 = (-1e99, 0.0)
    for k in range(201):
        lam = k / 200.0
        v = ll_m1(lam)
        if v > best_m1[0]:
            best_m1 = (v, lam)
    cen = best_m1[1]
    for k in range(-25, 26):
        lam = min(1.0, max(0.0, cen + k * 0.0002))
        v = ll_m1(lam)
        if v > best_m1[0]:
            best_m1 = (v, lam)

    m1_ll, m1_lam = best_m1
    m2_ll, m2_alp = ll0, 0.0
    if fit_m2:
        def ll_m2(alpha):
            ak = {k: alpha * v for k, v in p_marg.items()}
            tot_a = sum(ak.values())
            tot = 0.0
            for s in seqs:
                cnt = collections.Counter(s)
                c = len(s)
                tot += math.lgamma(tot_a) - math.lgamma(tot_a + c)
                for k, n in cnt.items():
                    tot += math.lgamma(ak[k] + n) - math.lgamma(ak[k])
            return tot

        best_m2 = (-1e99, 0.01)
        for i in range(401):
            alpha = 10.0 ** (-2.0 + 6.0 * i / 400.0)
            v = ll_m2(alpha)
            if v > best_m2[0]:
                best_m2 = (v, alpha)
        m2_ll, m2_alp = best_m2

    aic_m0 = -2.0 * ll0
    aic_m1 = -2.0 * m1_ll + 2.0
    aic_m2 = -2.0 * m2_ll + 2.0
    return {
        "ll0": ll0,
        "m1_ll": m1_ll,
        "m1_lambda": m1_lam,
        "m1_lrt": max(0.0, 2.0 * (m1_ll - ll0)),
        "m2_ll": m2_ll,
        "m2_alpha": m2_alp,
        "m2_lrt": max(0.0, 2.0 * (m2_ll - ll0)),
        "aic_m0": aic_m0,
        "aic_m1": aic_m1,
        "aic_m2": aic_m2,
        "delta_aic_m1_m2": aic_m1 - aic_m2,
    }


def eval_subset(tables_j, salt_indices, exclude_curve=None, exclude_table=None, fit_m2=True):
    deep_ps = []
    seqs = []
    multi = []
    for t in tables_j:
        if exclude_curve is not None and t["curve"] == exclude_curve:
            continue
        if exclude_table is not None and t["i"] == exclude_table:
            continue
        ds = [t["arr"][s]["P"] for s in salt_indices if t["arr"][s]["deep"]]
        deep_ps.extend(ds)
        if len(ds) >= 2:
            seqs.append(ds)
            multi.append({"i": t["i"], "curve": t["curve"], "c": len(ds), "locked": len(set(ds)) == 1, "seq": ds})
    if not deep_ps:
        return {"deep": 0, "multi": 0, "locked": 0, "p_marg": {}, "models": fit_models([], {}, fit_m2=fit_m2), "multi_items": []}
    cnt = collections.Counter(deep_ps)
    tot = len(deep_ps)
    p_marg = {k: v / tot for k, v in cnt.items()}
    models = fit_models(seqs, p_marg, fit_m2=fit_m2)
    return {
        "deep": tot,
        "multi": len(multi),
        "locked": sum(1 for x in multi if x["locked"]),
        "p_marg": p_marg,
        "models": models,
        "multi_items": multi,
    }


def main():
    t0 = time.perf_counter()
    raw_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in raw_bytes
    data_sha = hashlib.sha256(raw_bytes).hexdigest()
    raw = lzma.decompress(base64.b85decode(raw_bytes.replace(b"\n", b"")))
    assert raw[:8] == b"T2265D1\0" and len(raw) == 8 + 400 * 12 * 4

    Js = [8, 16, 32, 64]
    tables = []
    off = 8
    for i in range(400):
        J = Js[i // 100]
        curve = (i % 100) // 5
        arr = []
        for s in range(12):
            l2 = int.from_bytes(raw[off:off + 3], "little")
            det = raw[off + 3]
            off += 4
            prod = J * l2
            arr.append({"l2": l2, "P": det, "prod": prod, "deep": prod > 32_000_000})
        tables.append({"i": i, "J": J, "curve": curve, "arr": arr})
    assert off == len(raw)

    # Published T-2239 (S-02834) 12-salt reference estimates
    ref_t2239 = {
        8: {"lock_frac": 0.3902, "lambda": 0.1772, "lrt": 5.466},
        16: {"lock_frac": 0.4921, "lambda": 0.1284, "lrt": 2.566},
        32: {"lock_frac": 0.7049, "lambda": 0.0, "lrt": 0.0},
        64: {"lock_frac": 1.0, "lambda": 1.0, "lrt": 10.678},
    }

    per_j = {}
    for J in Js:
        tj = [t for t in tables if t["J"] == J]
        full12 = eval_subset(tj, range(12))
        orig8 = eval_subset(tj, range(8))
        new4 = eval_subset(tj, range(8, 12))
        half_a = eval_subset(tj, range(6))
        half_b = eval_subset(tj, range(6, 12))

        m12 = full12["models"]
        m8 = orig8["models"]
        multi = full12["multi_items"]
        p_marg = full12["p_marg"]
        M = full12["multi"]
        lk = full12["locked"]

        # Table and curve cluster bootstrap 95% CIs for lock fraction and curve CI for lambda
        rng = random.Random(SEED + J)
        tab_lk = []
        for _ in range(B_BOOT):
            tab_lk.append(sum(1 for _ in range(M) if multi[rng.randrange(M)]["locked"]) / M)

        by_c = {c: [t for t in tj if t["curve"] == c] for c in range(20)}
        cur_lk = []
        cur_lam = []
        for b_i in range(B_BOOT):
            picks = [rng.randrange(20) for _ in range(20)]
            sub_m = [x for c in picks for x in multi if x["curve"] == c]
            if sub_m:
                cur_lk.append(sum(1 for x in sub_m if x["locked"]) / len(sub_m))
            if b_i < 400:  # 400 curve-cluster resamples for M1 lambda CI
                sub_t = [t for c in picks for t in by_c[c]]
                ev = eval_subset(sub_t, range(12), fit_m2=False)
                if ev["multi"] >= 2:
                    cur_lam.append(ev["models"]["m1_lambda"])

        def cond_excess(sub):
            n = len(sub)
            if not n:
                return {"n": 0, "obs": None, "exp": None, "excess": None}
            obs = sum(1 for x in sub if x["locked"]) / n
            exp = sum(sum(v ** x["c"] for v in p_marg.values()) for x in sub) / n
            return {"n": n, "obs": round(obs, 4), "exp": round(exp, 4), "excess": round(obs - exp, 4)}

        c2 = cond_excess([x for x in multi if x["c"] == 2])
        c3p = cond_excess([x for x in multi if x["c"] >= 3])

        # Same-table 8 -> 12 salt transition counts
        trans = {"lk8_stay_lk12": 0, "lk8_to_sw12": 0, "sw8_stay_sw12": 0, "le1_8_to_lk12": 0, "le1_8_to_sw12": 0}
        for t in tj:
            d8 = [x["P"] for x in t["arr"][:8] if x["deep"]]
            d12 = [x["P"] for x in t["arr"] if x["deep"]]
            if len(d12) < 2:
                continue
            lk12 = len(set(d12)) == 1
            if len(d8) >= 2:
                lk8 = len(set(d8)) == 1
                if lk8 and lk12:
                    trans["lk8_stay_lk12"] += 1
                elif lk8 and not lk12:
                    trans["lk8_to_sw12"] += 1
                else:
                    trans["sw8_stay_sw12"] += 1
            else:
                if lk12:
                    trans["le1_8_to_lk12"] += 1
                else:
                    trans["le1_8_to_sw12"] += 1

        # Drop-one-salt, drop-one-curve, drop-one-table lambda stability
        dos_lam = [eval_subset(tj, [s for s in range(12) if s != drop], fit_m2=False)["models"]["m1_lambda"] for drop in range(12)]
        doc_lam = [eval_subset(tj, range(12), exclude_curve=c, fit_m2=False)["models"]["m1_lambda"] for c in range(20)]
        dot_lam = [eval_subset(tj, range(12), exclude_table=x["i"], fit_m2=False)["models"]["m1_lambda"] for x in multi]

        per_j[str(J)] = {
            "deep12": full12["deep"],
            "multi12": M,
            "locked12": lk,
            "switched12": M - lk,
            "lock_frac12": round(lk / M, 4),
            "lock_ci_table": [round(pct(tab_lk, 0.025), 4), round(pct(tab_lk, 0.975), 4)],
            "lock_ci_curve": [round(pct(cur_lk, 0.025), 4), round(pct(cur_lk, 0.975), 4)],
            "m1_lambda12": round(m12["m1_lambda"], 4),
            "m1_lambda_ci_curve": [round(pct(cur_lam, 0.025), 4), round(pct(cur_lam, 0.975), 4)],
            "m1_lrt12": round(m12["m1_lrt"], 3),
            "m2_alpha12": round(m12["m2_alpha"], 3),
            "m2_lrt12": round(m12["m2_lrt"], 3),
            "delta_aic_m1_m2": round(m12["delta_aic_m1_m2"], 3),
            "c2": c2,
            "c3plus": c3p,
            "halfA": {"multi": half_a["multi"], "lam": round(half_a["models"]["m1_lambda"], 4), "lrt": round(half_a["models"]["m1_lrt"], 3)},
            "halfB": {"multi": half_b["multi"], "lam": round(half_b["models"]["m1_lambda"], 4), "lrt": round(half_b["models"]["m1_lrt"], 3)},
            "orig8": {"multi": orig8["multi"], "lock_frac": round(orig8["locked"] / orig8["multi"], 4), "lam": round(m8["m1_lambda"], 4), "lrt": round(m8["m1_lrt"], 3)},
            "new4": {"deep": new4["deep"], "multi": new4["multi"], "locked": new4["locked"]},
            "t2239_ref": ref_t2239[J],
            "transitions_8_to_12": trans,
            "drop1_lam_range": {
                "salt": [round(min(dos_lam), 4), round(max(dos_lam), 4)],
                "curve": [round(min(doc_lam), 4), round(max(doc_lam), 4)],
                "table": [round(min(dot_lam), 4), round(max(dot_lam), 4)],
            },
        }

    j8 = per_j["8"]
    j32 = per_j["32"]
    j8_collapse = (j8["m1_lambda12"] < 0.20) or (j8["m1_lrt12"] < 3.84)
    j32_collapse = (j32["m1_lambda12"] < 0.20) or (j32["m1_lrt12"] < 3.84)
    j8_retain = (j8["m1_lambda12"] >= 0.35) and (j8["m1_lrt12"] >= 6.63)
    j32_retain = (j32["m1_lambda12"] >= 0.35) and (j32["m1_lrt12"] >= 6.63)

    if j8_collapse and j32_collapse:
        verdict = "supports"
    elif j8_retain or j32_retain:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2265",
        "data_sha256": data_sha,
        "specs": 400,
        "salts_total": 12,
        "fresh_runs": 1600,
        "per_J": per_j,
        "rule": {
            "j8_collapse": j8_collapse,
            "j32_collapse": j32_collapse,
            "j8_retain": j8_retain,
            "j32_retain": j32_retain,
        },
        "verdict": verdict,
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    js = json.dumps(out, sort_keys=True)
    assert len(js) < 6000, f"JSON too large: {len(js)} bytes"
    print(js)


if __name__ == "__main__":
    main()
