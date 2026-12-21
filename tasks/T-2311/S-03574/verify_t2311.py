#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2311 (rare-share leak law h=d*q at J8 vs J64)."""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (8, 64)
BASES = {64: 6040, 8: 6140}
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
    raw = zlib.decompress(base64.b64decode(open("t2311_pack.b64").read().strip()))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2311P1\0"
    pos = 8
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1

    tables = {}
    seen = set()
    deep_p_by_j = {8: [], 64: []}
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
        if is_deep:
            deep_p_by_j[J].append(dp)
    assert pos == len(raw) and len(tables) == 200

    res_j = {}
    for J in JS:
        p6_n = p6_steps = p6_deep = p6_exits = 0
        mx_n = mx_steps = mx_exits = 0
        p7_n = p7_steps = p7_exits = 0
        p6_recs = []
        s20_pairs = []
        cat_obs = {"p6": 0, "rl": 0, "rm": 0, "mx": 0}
        cat_exp = {"p6": 0.0, "rl": 0.0, "rm": 0.0, "mx": 0.0}
        dp_all = deep_p_by_j[J]
        qm = {p: dp_all.count(p) / len(dp_all) for p in set(dp_all)} if dp_all else {}
        for (ci, jv, table), arr in sorted(tables.items()):
            if jv != J:
                continue
            ds_all = [dp for is_d, dp in arr if is_d]
            if len(ds_all) >= 2:
                c = len(ds_all)
                s20_pairs.append((c, sum(1 for p in ds_all if p >= 7)))
                if all(p == 6 for p in ds_all):
                    cat_obs["p6"] += 1
                elif all(p >= 7 for p in ds_all):
                    cat_obs["rl" if len(set(ds_all)) == 1 else "rm"] += 1
                else:
                    cat_obs["mx"] += 1
                q6 = qm.get(6, 0.0)
                sr = sum(v ** c for k, v in qm.items() if k >= 7)
                cat_exp["p6"] += q6 ** c
                cat_exp["rl"] += sr
                cat_exp["rm"] += max(0.0, (1 - q6) ** c - sr)
                cat_exp["mx"] += max(0.0, 1 - q6 ** c - (1 - q6) ** c)

            ds4 = [dp for is_d, dp in arr[:4] if is_d]
            if len(ds4) < 2:
                continue
            st0 = state_of(ds4)
            cum = list(ds4)
            exited = False
            st = d_st = ex = 0
            for sidx in range(4, 20):
                is_d, dp = arr[sidx]
                if is_d:
                    cum.append(dp)
                if not exited:
                    st += 1
                    if is_d:
                        d_st += 1
                    if state_of(cum) != st0:
                        exited = True
                        ex = 1
            if st0 == "p6":
                p6_n += 1; p6_steps += st; p6_deep += d_st; p6_exits += ex
                p6_recs.append((ci, st, d_st, ex))
            elif st0 == "mx":
                mx_n += 1; mx_steps += st; mx_exits += ex
            elif st0 == "p7":
                p7_n += 1; p7_steps += st; p7_exits += ex

        d_rate = p6_deep / p6_steps if p6_steps else 0.0
        q_rate = p6_exits / p6_deep if p6_deep else 0.0
        h_p6 = p6_exits / p6_steps if p6_steps else 0.0
        assert abs(h_p6 - d_rate * q_rate) < 1e-12
        h_mx = mx_exits / mx_steps if mx_steps else 0.0
        h_p7 = p7_exits / p7_steps if p7_steps else None
        rare_all = sum(1 for p in dp_all if p >= 7)
        q_marg = rare_all / len(dp_all) if dp_all else 0.0
        # Bootstrap P6 hazard (table + curve, B=1000)
        rng = random.Random(0x5432333131 ^ J)
        tb = []
        if p6_recs:
            for _ in range(1000):
                smp = [p6_recs[rng.randrange(len(p6_recs))] for _ in range(len(p6_recs))]
                tb.append(sum(x[3] for x in smp) / sum(x[1] for x in smp))
            tb.sort()
        ci_p6 = [round(tb[25], 5), round(tb[975], 5)] if tb else None
        res_j[str(J)] = {
            "deep_n": len(dp_all),
            "rare_n": rare_all,
            "q_marg": round(q_marg, 5),
            "p_hist": {str(p): dp_all.count(p) for p in sorted(set(dp_all))},
            "p6": {"n": p6_n, "st": p6_steps, "ds": p6_deep, "ex": p6_exits, "d": round(d_rate, 5), "q": round(q_rate, 5), "h": round(h_p6, 5), "ci": ci_p6},
            "mx": {"n": mx_n, "st": mx_steps, "ex": mx_exits, "h": round(h_mx, 5)},
            "p7": {"n": p7_n, "st": p7_steps, "ex": p7_exits, "h": round(h_p7, 5) if h_p7 is not None else None},
            "cat_obs": cat_obs,
            "cat_exp": {k: round(v, 2) for k, v in cat_exp.items()},
            "mod": fit_m0_m1_m2(s20_pairs),
        }

    q8 = res_j["8"]["q_marg"]
    q64 = res_j["64"]["q_marg"]
    q_ratio = (q8 / q64) if q64 > 0 else 999.0
    h8 = res_j["8"]["p6"]["h"]
    h64 = res_j["64"]["p6"]["h"]
    h_ratio = (h8 / h64) if h64 > 0 else (999.0 if h8 > 0 else 1.0)
    st8 = res_j["8"]["p6"]["st"]
    st64 = res_j["64"]["p6"]["st"]
    mx8 = res_j["8"]["mx"]["h"]
    mx64 = res_j["64"]["mx"]["h"]

    sup = (q_ratio >= 3.0 and h_ratio >= 2.0 and st8 >= 150 and st64 >= 150 and mx8 <= 0.015 and mx64 <= 0.015)
    ref = (q_ratio < 1.5 or h64 > h8 or mx8 > 0.03 or mx64 > 0.03)
    verdict = "supports" if sup else ("refutes" if ref else "inconclusive")

    out = {
        "task": "T-2311",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha[:16],
        "runs": 4000,
        "q_ratio_8_64": round(q_ratio, 4),
        "h_ratio_8_64": round(h_ratio, 4),
        "by_j": res_j,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print(js)

if __name__ == "__main__":
    main()
