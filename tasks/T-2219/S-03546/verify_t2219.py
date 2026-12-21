#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2219 (table-intrinsic trap period lock across 8 salts)."""
import base64
import hashlib
import json
import random
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (8, 16, 32, 64)
BASES = {8: 3040, 16: 3140, 32: 3240, 64: 3340}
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

def main():
    t0 = time.monotonic()
    raw = zlib.decompress(base64.b64decode(open("t2219_pack.b64").read().strip()))
    sha = hashlib.sha256(raw).hexdigest()
    assert raw[:8] == b"T2219P1\0"
    pos = 8
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1

    # 400 tables x 8 salts = 3,200 rows: ci(1), J(1), table(2), sidx(1), l16(4), dp(1) = 10 bytes
    tables = {}
    seen = set()
    deep_by_j = {J: [] for J in JS}
    for _ in range(3200):
        ci, J, table, sidx, l16, dp = struct.unpack_from("<BBHBIB", raw, pos)
        pos += 10
        assert 0 <= ci < 20 and J in JS and 0 <= sidx < 8
        assert BASES[J] <= table < BASES[J] + 100 and (table - BASES[J]) // 5 == ci
        assert 0 <= dp <= 64
        key = (ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        prod = J * l16
        is_deep = prod > PROD_DEEP
        tkey = (ci, J, table)
        tables.setdefault(tkey, []).append((sidx, prod, is_deep, dp))
        if is_deep:
            deep_by_j[J].append(dp)
    assert pos == len(raw) and len(tables) == 400

    # Multi-deep tables (>= 2 deep salts out of 8)
    multi = []
    any_deep_n = 0
    for tkey, entries in sorted(tables.items()):
        ci, J, table = tkey
        drows = [e for e in entries if e[2]]
        if drows:
            any_deep_n += 1
        if len(drows) >= 2:
            pset = tuple(sorted({e[3] for e in drows}))
            locked = (len(pset) == 1)
            multi.append({
                "ci": ci, "J": J, "table": table,
                "k": len(drows), "pset": pset, "locked": locked,
                "prods": [e[1] for e in drows],
            })

    n_multi = len(multi)
    obs_locked = sum(1 for m in multi if m["locked"])
    obs_frac = obs_locked / n_multi if n_multi else 0.0

    # Per-J stats + period-set histograms
    by_j = {}
    lock_hist = {}
    switch_hist = {}
    for J in JS:
        jm = [m for m in multi if m["J"] == J]
        jl = sum(1 for m in jm if m["locked"])
        t_any = sum(1 for tkey, es in tables.items() if tkey[1] == J and any(e[2] for e in es))
        by_j[str(J)] = {
            "any_d": t_any,
            "multi": len(jm),
            "locked": jl,
            "frac": round(jl / len(jm), 5) if jm else None,
            "deep_n": len(deep_by_j[J]),
            "deep_p": {str(k): deep_by_j[J].count(k) for k in sorted(set(deep_by_j[J]))},
        }
    for m in multi:
        lbl = ",".join(map(str, m["pset"]))
        if m["locked"]:
            lock_hist[lbl] = lock_hist.get(lbl, 0) + 1
        else:
            switch_hist[lbl] = switch_hist.get(lbl, 0) + 1

    # Table-cluster and curve-cluster bootstrap (B=2000)
    rng = random.Random(0x5432323139424f4f)
    B = 2000
    t_boots = []
    for _ in range(B):
        samp = [multi[rng.randrange(n_multi)] for _ in range(n_multi)]
        t_boots.append(sum(1 for m in samp if m["locked"]) / n_multi)
    t_boots.sort()
    ci_tbl = [round(t_boots[int(0.025 * B)], 5), round(t_boots[int(0.975 * B)], 5)]

    curve_map = {ci: [] for ci in range(20)}
    for m in multi:
        curve_map[m["ci"]].append(1 if m["locked"] else 0)
    c_boots = []
    for _ in range(B):
        tot = lk = 0
        for _ in range(20):
            arr = curve_map[rng.randrange(20)]
            tot += len(arr)
            lk += sum(arr)
        if tot > 0:
            c_boots.append(lk / tot)
    c_boots.sort()
    ci_crv = [round(c_boots[int(0.025 * B)], 5), round(c_boots[int(0.975 * B)], 5)]

    # Per-J marginal-period-draw null (2000 draws)
    rng_n = random.Random(0x54323231394e554c)
    null_counts = []
    for _ in range(B):
        lk = 0
        for m in multi:
            pool = deep_by_j[m["J"]]
            p0 = pool[rng_n.randrange(len(pool))]
            if all(pool[rng_n.randrange(len(pool))] == p0 for _ in range(m["k"] - 1)):
                lk += 1
        null_counts.append(lk)
    null_counts.sort()
    null_mean = sum(null_counts) / B
    null_p95 = null_counts[int(0.95 * B)]
    null_p_ge = sum(1 for x in null_counts if x >= obs_locked) / B

    # Secondary: locked vs switched deep count & prod stats, and J confinement
    lk_list = [m for m in multi if m["locked"]]
    sw_list = [m for m in multi if not m["locked"]]
    def sec_summary(lst):
        if not lst:
            return {"n": 0}
        ks = [m["k"] for m in lst]
        ps = [v for m in lst for v in m["prods"]]
        return {
            "n": len(lst),
            "mean_k": round(sum(ks) / len(ks), 3),
            "min_prod_M": round(min(ps) / 1e6, 2),
            "med_prod_M": round(sorted(ps)[len(ps) // 2] / 1e6, 2),
            "max_prod_M": round(max(ps) / 1e6, 2),
        }
    sw_by_j = {str(J): sum(1 for m in sw_list if m["J"] == J) for J in JS}
    sw_confined_le32 = (sw_by_j["64"] == 0)

    # Pre-registered verdict (note both curve and table CI lower bounds checked conservatively)
    qual_js = [by_j[str(J)] for J in JS if by_j[str(J)]["multi"] >= 10]
    all_qual_ge70 = all(q["frac"] >= 0.70 for q in qual_js)
    any_qual_lt50 = any(q["frac"] < 0.50 for q in qual_js)
    if obs_frac >= 0.80 and min(ci_tbl[0], ci_crv[0]) > 0.70 and all_qual_ge70 and obs_locked > null_p95:
        verdict = "supports"
    elif obs_frac < 0.60 or any_qual_lt50 or obs_locked <= null_p95:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2219",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "sha": sha[:16],
        "tables": 400,
        "runs": 3200,
        "any_deep": any_deep_n,
        "multi_deep": n_multi,
        "obs_locked": obs_locked,
        "obs_frac": round(obs_frac, 5),
        "ci95_tbl": ci_tbl,
        "ci95_crv": ci_crv,
        "null_mean": round(null_mean, 2),
        "null_p95": null_p95,
        "null_ratio": round(obs_locked / null_mean, 4) if null_mean > 0 else None,
        "null_p_ge": round(null_p_ge, 5),
        "by_j": by_j,
        "lock_hist": lock_hist,
        "switch_hist": switch_hist,
        "sw_by_j": sw_by_j,
        "sw_confined_le32": sw_confined_le32,
        "sec_locked": sec_summary(lk_list),
        "sec_switched": sec_summary(sw_list),
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print(js)

if __name__ == "__main__":
    main()
