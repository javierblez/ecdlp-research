#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2267 (two-channel table segregation, scalar-class G6)."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (8, 16, 32, 64)
BASES = {8: 4240, 16: 4340, 32: 4440, 64: 4540}
PROD_DEEP = 32_000_000

def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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

def log_binom(c, r):
    return math.lgamma(c + 1) - math.lgamma(r + 1) - math.lgamma(c - r + 1)

def fit_m0_m1_m2(pairs):
    """Fit M0 (iid Bin), M1 (Beta-Bin), M2 (2-channel mixture: (1-lam)*delta0 + lam*Bin(c, alpha))."""
    if not pairs:
        return None
    tot_c = sum(c for c, _ in pairs)
    tot_r = sum(r for _, r in pairs)
    if tot_r == 0 or tot_r == tot_c:
        return {"n": len(pairs), "tot_c": tot_c, "tot_r": tot_r, "m0_ll": 0.0, "m1_ll": 0.0, "m2_ll": 0.0}
    lcomb = [log_binom(c, r) for c, r in pairs]
    q0 = tot_r / tot_c
    ll0 = sum(lc + r * math.log(q0) + (c - r) * math.log(1.0 - q0) for lc, (c, r) in zip(lcomb, pairs))
    aic0 = -2.0 * ll0 + 2.0

    # M1: Beta-binomial overdispersion concentration kappa = a + b (grid search on log10(kappa))
    best_ll1 = ll0
    best_kap = 1e9
    for gi in range(-20, 61):
        kap = 10.0 ** (gi / 10.0)
        a = kap * q0
        b = kap * (1.0 - q0)
        ab_term = math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
        ll = sum(lc + ab_term + math.lgamma(r + a) + math.lgamma(c - r + b) - math.lgamma(c + a + b) for lc, (c, r) in zip(lcomb, pairs))
        if ll > best_ll1:
            best_ll1 = ll
            best_kap = kap
    lrt1 = 2.0 * (best_ll1 - ll0)
    aic1 = -2.0 * best_ll1 + 4.0

    # M2: Two-channel mixture (1 - lam) * I(r==0) + lam * Bin(c, alpha) via multi-start EM
    best_ll2 = ll0
    best_lam = 1.0
    best_alp = q0
    for alp0 in (0.1, 0.3, 0.5, 0.7, 0.9, 0.98):
        lam = 0.5
        alp = alp0
        for _ in range(80):
            ws = []
            for c, r in pairs:
                p_bin = (alp ** r) * ((1.0 - alp) ** (c - r))
                if r == 0:
                    num = lam * p_bin
                    den = (1.0 - lam) + num
                    ws.append(num / den if den > 0 else 0.0)
                else:
                    ws.append(1.0)
            sum_w = sum(ws)
            lam = max(1e-6, min(1.0, sum_w / len(pairs)))
            den_a = sum(w * c for w, (c, _) in zip(ws, pairs))
            num_a = sum(w * r for w, (_, r) in zip(ws, pairs))
            alp = max(1e-6, min(1.0 - 1e-6, num_a / den_a)) if den_a > 0 else q0
        ll = 0.0
        for lc, (c, r) in zip(lcomb, pairs):
            p_bin = math.exp(lc + r * math.log(alp) + (c - r) * math.log(1.0 - alp))
            if r == 0:
                ll += math.log(max((1.0 - lam) + lam * p_bin, 1e-300))
            else:
                ll += math.log(max(lam * p_bin, 1e-300))
        if ll > best_ll2:
            best_ll2 = ll
            best_lam = lam
            best_alp = alp
    lrt2 = 2.0 * (best_ll2 - ll0)
    aic2 = -2.0 * best_ll2 + 4.0
    return {
        "m0": [round(q0, 4), round(ll0, 2), round(aic0, 2)],
        "m1": [round(best_kap, 2), round(best_ll1, 2), round(lrt1, 2), round(aic1, 2)],
        "m2": [round(best_lam, 4), round(best_alp, 4), round(best_ll2, 2), round(lrt2, 2), round(aic2, 2)],
    }

def classify_and_exp(multi, qmap_by_j):
    obs = {"p6": 0, "rl": 0, "rm": 0, "mx": 0}
    exp = {"p6": 0.0, "rl": 0.0, "rm": 0.0, "mx": 0.0}
    for m in multi:
        c = m["c"]
        ps = m["ps"]
        all6 = all(p == 6 for p in ps)
        all_rare = all(p >= 7 for p in ps)
        if all6:
            obs["p6"] += 1
        elif all_rare:
            if len(set(ps)) == 1:
                obs["rl"] += 1
            else:
                obs["rm"] += 1
        else:
            obs["mx"] += 1
        qm = qmap_by_j[m["J"]]
        q6 = qm.get(6, 0.0)
        q6c = q6 ** c
        qr = max(0.0, 1.0 - q6)
        qrc = qr ** c
        s_rare_c = sum(v ** c for k, v in qm.items() if k >= 7)
        exp["p6"] += q6c
        exp["rl"] += s_rare_c
        exp["rm"] += max(0.0, qrc - s_rare_c)
        exp["mx"] += max(0.0, 1.0 - q6c - qrc)
    return obs, exp

def main():
    t0 = time.monotonic()
    raw = zlib.decompress(base64.b64decode(open("t2267_pack.b64").read().strip()))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2267P1\0"
    pos = 8
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1

    tables = {}
    seen = set()
    deep_p_by_j = {J: [] for J in JS}
    rare_by_q = [0, 0, 0, 0]
    deep_by_q = [0, 0, 0, 0]
    for _ in range(4800):
        ci, J, table, sidx, l16, dp = struct.unpack_from("<BBHBIB", raw, pos)
        pos += 10
        assert 0 <= ci < 20 and J in JS and 0 <= sidx < 12
        assert BASES[J] <= table < BASES[J] + 100 and (table - BASES[J]) // 5 == ci
        assert 0 <= dp <= 64
        key = (ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        is_deep = (J * l16) > PROD_DEEP
        tkey = (ci, J, table)
        tables.setdefault(tkey, []).append((sidx, dp, is_deep))
        if is_deep:
            deep_p_by_j[J].append(dp)
            deep_by_q[ci // 5] += 1
            if dp >= 7:
                rare_by_q[ci // 5] += 1
    assert pos == len(raw) and len(tables) == 400

    # Marginal period distributions per J
    qmap_by_j = {}
    for J in JS:
        arr = deep_p_by_j[J]
        n = len(arr)
        qmap_by_j[J] = {p: arr.count(p) / n for p in sorted(set(arr))} if n else {}

    multi = []
    for (ci, J, table), es in sorted(tables.items()):
        ds = [e[1] for e in es if e[2]]
        if len(ds) >= 2:
            multi.append({"ci": ci, "J": J, "table": table, "c": len(ds), "ps": ds, "r": sum(1 for p in ds if p >= 7)})

    obs_all, exp_all = classify_and_exp(multi, qmap_by_j)
    ex_all = {k: round(obs_all[k] - exp_all[k], 2) for k in obs_all}
    ro_n = obs_all["rl"] + obs_all["rm"]
    ro_lock = obs_all["rl"] / ro_n if ro_n > 0 else 0.0
    exp_ro_lock = exp_all["rl"] / (exp_all["rl"] + exp_all["rm"]) if (exp_all["rl"] + exp_all["rm"]) > 0 else 0.0

    by_j = {}
    for J in JS:
        jm = [m for m in multi if m["J"] == J]
        oj, ej = classify_and_exp(jm, qmap_by_j)
        by_j[str(J)] = {
            "n": len(jm),
            "obs": [oj["p6"], oj["rl"], oj["rm"], oj["mx"]],
            "exp": [round(ej["p6"], 1), round(ej["rl"], 1), round(ej["rm"], 1), round(ej["mx"], 1)],
            "mod": fit_m0_m1_m2([(m["c"], m["r"]) for m in jm]),
        }

    # c-conditional excess (c=2, c=3..4, c>=5)
    by_c = {}
    for lbl, pred in (("c2", lambda c: c == 2), ("c34", lambda c: 3 <= c <= 4), ("c5p", lambda c: c >= 5)):
        sub = [m for m in multi if pred(m["c"])]
        os_, es_ = classify_and_exp(sub, qmap_by_j)
        by_c[lbl] = {"n": len(sub), "obs": [os_["p6"], os_["rl"], os_["rm"], os_["mx"]], "exp": [round(es_["p6"], 1), round(es_["rl"], 1), round(es_["rm"], 1), round(es_["mx"], 1)]}

    # Pooled M0/M1/M2
    mod_all = fit_m0_m1_m2([(m["c"], m["r"]) for m in multi])

    # Table-cluster & curve-cluster bootstrap CIs on pure-P6 excess, rare-locked excess, mixed deficit, rare-only lock
    rng = random.Random(0x5432323637424f4f)
    B = 1000
    def boot_stats(samp):
        o, e = classify_and_exp(samp, qmap_by_j)
        ron = o["rl"] + o["rm"]
        return (o["p6"] - e["p6"], o["rl"] - e["rl"], e["mx"] - o["mx"], o["rl"] / ron if ron > 0 else None)
    tb = [boot_stats([multi[rng.randrange(len(multi))] for _ in range(len(multi))]) for _ in range(B)]
    cmap = {ci: [] for ci in range(20)}
    for m in multi:
        cmap[m["ci"]].append(m)
    cb = []
    for _ in range(B):
        samp = [m for _ in range(20) for m in cmap[rng.randrange(20)]]
        if samp:
            cb.append(boot_stats(samp))
    def ci_of(arr, idx):
        vals = sorted(x[idx] for x in arr if x[idx] is not None)
        if not vals:
            return None
        return [round(vals[int(0.025 * len(vals))], 3), round(vals[int(0.975 * len(vals))], 3)]
    cis = {
        "p6_ex_tbl": ci_of(tb, 0), "rl_ex_tbl": ci_of(tb, 1), "mx_def_tbl": ci_of(tb, 2), "ro_lk_tbl": ci_of(tb, 3),
        "p6_ex_crv": ci_of(cb, 0), "rl_ex_crv": ci_of(cb, 1), "mx_def_crv": ci_of(cb, 2), "ro_lk_crv": ci_of(cb, 3),
    }

    mx_def = exp_all["mx"] - obs_all["mx"]
    rl_ex = obs_all["rl"] - exp_all["rl"]
    p6_ex = obs_all["p6"] - exp_all["p6"]
    if ro_n >= 5 and ro_lock >= 0.80 and rl_ex >= 5.0 and mx_def >= 5.0 and p6_ex > 0.0:
        verdict = "supports"
    elif (ro_n > 0 and ro_lock < 0.60) or obs_all["rl"] <= exp_all["rl"] or mx_def <= 0.0:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2267",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha[:16],
        "runs": 4800,
        "multi": len(multi),
        "obs": obs_all,
        "exp": {k: round(v, 2) for k, v in exp_all.items()},
        "excess": ex_all,
        "mx_def": round(mx_def, 2),
        "ro_n": ro_n,
        "ro_lock": round(ro_lock, 4),
        "exp_ro_lock": round(exp_ro_lock, 4),
        "rare_q": rare_by_q,
        "deep_q": deep_by_q,
        "mod_all": mod_all,
        "by_j": by_j,
        "by_c": by_c,
        "cis": cis,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print(js)

if __name__ == "__main__":
    main()
