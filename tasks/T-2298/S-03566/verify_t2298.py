#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2298 (prospective Markov hazard validation)."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (16, 32)
BASES = {16: 5740, 32: 5840}
PROD_DEEP = 32_000_000
STATES = ("p6", "mx", "p7", "hi", "rm")
PRED_H = {"p6": 0.02293, "p7": 0.00641, "mx": 0.011, "hi": 0.20, "rm": 0.29}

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

def state_of(ps):
    s = set(ps)
    if s == {6}:
        return "p6"
    if 6 in s:
        return "mx"
    if s == {7}:
        return "p7"
    if len(s) == 1:
        return "hi"
    return "rm"

def log_binom(c, r):
    return math.lgamma(c + 1) - math.lgamma(r + 1) - math.lgamma(c - r + 1)

def fit_m0_m1_m2(pairs):
    if not pairs:
        return None
    tc = sum(c for c, _ in pairs)
    tr = sum(r for _, r in pairs)
    if tr == 0 or tr == tc:
        return {"n": len(pairs), "tc": tc, "tr": tr}
    lc = [log_binom(c, r) for c, r in pairs]
    q0 = tr / tc
    ll0 = sum(l + r * math.log(q0) + (c - r) * math.log(1 - q0) for l, (c, r) in zip(lc, pairs))
    b1 = (ll0, 1e9)
    for gi in range(-20, 61):
        kap = 10.0 ** (gi / 10.0)
        a, b = kap * q0, kap * (1 - q0)
        ab = math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
        ll = sum(l + ab + math.lgamma(r + a) + math.lgamma(c - r + b) - math.lgamma(c + a + b) for l, (c, r) in zip(lc, pairs))
        if ll > b1[0]:
            b1 = (ll, kap)
    b2 = (ll0, 1.0, q0)
    for a0 in (0.1, 0.3, 0.6, 0.9):
        lam, alp = 0.5, a0
        for _ in range(80):
            ws = []
            for c, r in pairs:
                pb = (alp ** r) * ((1 - alp) ** (c - r))
                if r == 0:
                    num = lam * pb
                    ws.append(num / ((1 - lam) + num) if (1 - lam) + num > 0 else 0.0)
                else:
                    ws.append(1.0)
            lam = max(1e-6, min(1.0, sum(ws) / len(pairs)))
            da = sum(w * c for w, (c, _) in zip(ws, pairs))
            na = sum(w * r for w, (_, r) in zip(ws, pairs))
            alp = max(1e-6, min(1 - 1e-6, na / da)) if da > 0 else q0
        ll = sum(math.log(max((1 - lam) * (1 if r == 0 else 0) + lam * math.exp(l + r * math.log(alp) + (c - r) * math.log(1 - alp)), 1e-300)) for l, (c, r) in zip(lc, pairs))
        if ll > b2[0]:
            b2 = (ll, lam, alp)
    return {
        "m0": [round(q0, 4), round(-2 * ll0 + 2, 2)],
        "m1": [round(b1[1], 2), round(2 * (b1[0] - ll0), 2), round(-2 * b1[0] + 4, 2)],
        "m2": [round(b2[1], 4), round(b2[2], 4), round(2 * (b2[0] - ll0), 2), round(-2 * b2[0] + 4, 2)],
    }

def main():
    t0 = time.monotonic()
    raw = zlib.decompress(base64.b64decode(open("t2298_pack.b64").read().strip()))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2298P1\0"
    pos = 8
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1

    tables = {}
    seen = set()
    for _ in range(4000):
        ci, J, table, sidx, l16, dp = struct.unpack_from("<BBHBIB", raw, pos)
        pos += 10
        assert 0 <= ci < 20 and J in JS and 0 <= sidx < 20
        assert BASES[J] <= table < BASES[J] + 100 and (table - BASES[J]) // 5 == ci
        assert 0 <= dp <= 64
        key = (ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        is_deep = (J * l16) > PROD_DEEP
        tables.setdefault((ci, J, table), [None] * 20)[sidx] = (is_deep, dp)
    assert pos == len(raw) and len(tables) == 200

    haz_all = {s: {"n": 0, "steps": 0, "exits": 0, "surv": [0, 0, 0, 0]} for s in STATES}
    haz_j = {str(J): {s: [0, 0, 0] for s in STATES} for J in JS}  # n, steps, exits
    p6_records = []
    s20_pairs = {16: [], 32: []}

    for (ci, J, table), arr in sorted(tables.items()):
        assert all(x is not None for x in arr)
        all_ds = [dp for is_d, dp in arr if is_d]
        if len(all_ds) >= 2:
            s20_pairs[J].append((len(all_ds), sum(1 for p in all_ds if p >= 7)))
        ds4 = [dp for is_d, dp in arr[:4] if is_d]
        if len(ds4) < 2:
            continue
        st0 = state_of(ds4)
        haz_all[st0]["n"] += 1
        haz_j[str(J)][st0][0] += 1
        cum = list(ds4)
        exited = False
        ex_m = None
        steps = 0
        for sidx in range(4, 20):
            is_d, dp = arr[sidx]
            if is_d:
                cum.append(dp)
            if not exited:
                steps += 1
                if state_of(cum) != st0:
                    exited = True
                    ex_m = sidx - 3  # 1..16
        ex_flag = 1 if exited else 0
        haz_all[st0]["steps"] += steps
        haz_all[st0]["exits"] += ex_flag
        haz_j[str(J)][st0][1] += steps
        haz_j[str(J)][st0][2] += ex_flag
        for mi, m in enumerate((4, 8, 12, 16)):
            if (not exited) or (ex_m > m):
                haz_all[st0]["surv"][mi] += 1
        if st0 == "p6":
            p6_records.append((ci, J, table, steps, ex_flag))

    summ = {}
    for s in STATES:
        d = haz_all[s]
        h = d["exits"] / d["steps"] if d["steps"] > 0 else None
        surv_obs = [round(v / d["n"], 4) for v in d["surv"]] if d["n"] > 0 else None
        surv_pred = [round((1.0 - PRED_H[s]) ** m, 4) for m in (4, 8, 12, 16)]
        summ[s] = {
            "n": d["n"], "steps": d["steps"], "exits": d["exits"],
            "h": round(h, 5) if h is not None else None,
            "pred_h": PRED_H[s],
            "surv_obs": surv_obs,
            "surv_pred": surv_pred,
        }

    # Bootstrap 95% CIs for P6 hazard (table-level and curve-level, B=2000)
    rng = random.Random(0x5432323938424f4f)
    B = 2000
    np6 = len(p6_records)
    tb = []
    for _ in range(B):
        samp = [p6_records[rng.randrange(np6)] for _ in range(np6)]
        tb.append(sum(x[4] for x in samp) / sum(x[3] for x in samp))
    tb.sort()
    cmap = {ci: [] for ci in range(20)}
    for rec in p6_records:
        cmap[rec[0]].append(rec)
    cb = []
    for _ in range(B):
        st_sum = ex_sum = 0
        for _ in range(20):
            for rec in cmap[rng.randrange(20)]:
                st_sum += rec[3]
                ex_sum += rec[4]
        if st_sum > 0:
            cb.append(ex_sum / st_sum)
    cb.sort()
    p6_ci_tbl = [round(tb[int(0.025 * B)], 5), round(tb[int(0.975 * B)], 5)]
    p6_ci_crv = [round(cb[int(0.025 * B)], 5), round(cb[int(0.975 * B)], 5)]

    # Pre-registered verdict
    p6_st, h_p6 = haz_all["p6"]["steps"], summ["p6"]["h"] or 0.0
    mx_st, h_mx = haz_all["mx"]["steps"], summ["mx"]["h"] or 0.0
    p7_st, h_p7 = haz_all["p7"]["steps"], summ["p7"]["h"] or 0.0

    sup = (
        p6_st >= 300 and 0.016 <= h_p6 <= 0.032
        and mx_st >= 150 and h_mx <= 0.015
        and (p7_st < 30 or 0.001 <= h_p7 <= 0.015)
    )
    ref = (
        (p6_st > 0 and (h_p6 < 0.012 or h_p6 > 0.042))
        or (mx_st > 0 and h_mx > 0.03)
        or (p7_st >= 30 and h_p7 > 0.025)
    )
    verdict = "supports" if sup else ("refutes" if ref else "inconclusive")

    out = {
        "task": "T-2298",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha[:16],
        "tables": 200,
        "runs": 4000,
        "haz_all": summ,
        "haz_j": haz_j,
        "p6_ci_tbl": p6_ci_tbl,
        "p6_ci_crv": p6_ci_crv,
        "mod_16": fit_m0_m1_m2(s20_pairs[16]),
        "mod_32": fit_m0_m1_m2(s20_pairs[32]),
        "mod_all": fit_m0_m1_m2(s20_pairs[16] + s20_pairs[32]),
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print(js)

if __name__ == "__main__":
    main()
