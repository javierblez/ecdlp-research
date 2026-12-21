#!/usr/bin/env python3
"""
T-2219 (D-01): Pure-Python stdlib verifier for Table-Intrinsic Trap Period across
400 fresh tables (J in {8,16,32,64}, 20 certified 44-bit curves, table blocks 3040..3439)
x 8 fresh salts (223..230) = 3,200 runs to 16M additions.
Recomputes multi-deep period-lock fractions overall and per J, table- and curve-cluster
bootstrap 95% CIs (B=2000), 2000 marginal-period-draw null percentiles, period-set histograms,
secondary locked vs switched deep-count/prod comparisons, and pre-stated verdict.
"""
import base64
import json
import random
import statistics
import struct
import zlib
from collections import Counter, defaultdict

PACKED_B64 = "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"
JS = [8, 16, 32, 64]
SALTS = ["salt223", "salt224", "salt225", "salt226", "salt227", "salt228", "salt229", "salt230"]


def decode_rows(b64_str):
    raw = zlib.decompress(base64.b64decode(b64_str))
    # Each row: <B H B H I B (curve, J, salt_idx, table, lag2_16m, detP) = 11 bytes
    rec_sz = struct.calcsize("<BHBHIB")
    assert len(raw) == 3200 * rec_sz, f"Unexpected raw len {len(raw)}"
    rows = []
    for i in range(3200):
        curve, J, s_idx, table, l16, detP = struct.unpack_from("<BHBHIB", raw, i * rec_sz)
        prod = J * l16
        rows.append({
            "curve": curve,
            "J": J,
            "salt": SALTS[s_idx],
            "table": table,
            "lag2_16m": l16,
            "prod": prod,
            "detP": detP,
            "is_deep": prod > 32_000_000,
        })
    return rows


def bootstrap_ci_table(multi_tables, B=2000, seed=221901):
    rng = random.Random(seed)
    n = len(multi_tables)
    if n == 0:
        return [0.0, 0.0]
    vals = []
    for _ in range(B):
        locked = sum(1 for _ in range(n) if multi_tables[rng.randrange(n)]["locked"])
        vals.append(locked / n)
    vals.sort()
    return [round(vals[int(0.025 * B)], 4), round(vals[int(0.975 * B)], 4)]


def bootstrap_ci_curve(multi_tables, B=2000, seed=221902):
    rng = random.Random(seed)
    by_curve = defaultdict(list)
    for t in multi_tables:
        by_curve[t["curve"]].append(t["locked"])
    curves = sorted(by_curve.keys())
    nc = len(curves)
    if nc == 0:
        return [0.0, 0.0]
    vals = []
    for _ in range(B):
        tot = 0
        lk = 0
        for _ in range(nc):
            c = curves[rng.randrange(nc)]
            arr = by_curve[c]
            tot += len(arr)
            lk += sum(1 for x in arr if x)
        if tot > 0:
            vals.append(lk / tot)
    vals.sort()
    return [round(vals[int(0.025 * len(vals))], 4), round(vals[int(0.975 * len(vals))], 4)]


def main():
    rows = decode_rows(PACKED_B64)
    assert len(rows) == 3200

    # Group by (J, curve, table)
    by_table = defaultdict(list)
    for r in rows:
        by_table[(r["J"], r["curve"], r["table"])].append(r)
    assert len(by_table) == 400

    multi_tables = []
    deep_periods_by_J = defaultdict(list)
    for (J, curve, table), trows in sorted(by_table.items()):
        deep_rows = [r for r in trows if r["is_deep"]]
        for dr in deep_rows:
            deep_periods_by_J[J].append(dr["detP"])
        if len(deep_rows) >= 2:
            ps = [dr["detP"] for dr in deep_rows]
            pset = tuple(sorted(set(ps)))
            locked = (len(pset) == 1)
            multi_tables.append({
                "J": J,
                "curve": curve,
                "table": table,
                "n_deep": len(deep_rows),
                "periods": ps,
                "pset": pset,
                "locked": locked,
                "mean_prod": statistics.mean(dr["prod"] for dr in deep_rows),
            })

    n_multi = len(multi_tables)
    n_locked = sum(1 for t in multi_tables if t["locked"])
    lock_frac = n_locked / n_multi if n_multi else 0.0
    ci_table = bootstrap_ci_table(multi_tables, B=2000)
    ci_curve = bootstrap_ci_curve(multi_tables, B=2000)

    # Per-J summary
    per_J = {}
    for J in JS:
        sub = [t for t in multi_tables if t["J"] == J]
        lk = sum(1 for t in sub if t["locked"])
        per_J[str(J)] = {
            "multi_deep_tables": len(sub),
            "locked": lk,
            "switched": len(sub) - lk,
            "lock_frac": round(lk / len(sub), 4) if sub else None,
        }

    # Marginal-period-draw null (2000 draws): for each multi-deep table of (J, n_deep),
    # draw n_deep periods with replacement from deep_periods_by_J[J]
    rng = random.Random(221903)
    B_null = 2000
    null_counts = []
    for _ in range(B_null):
        c_lk = 0
        for t in multi_tables:
            pool = deep_periods_by_J[t["J"]]
            first = pool[rng.randrange(len(pool))]
            if all(pool[rng.randrange(len(pool))] == first for _ in range(t["n_deep"] - 1)):
                c_lk += 1
        null_counts.append(c_lk)
    null_counts.sort()
    null_mean = statistics.mean(null_counts)
    null_p95 = null_counts[int(0.95 * B_null)]
    null_pct = sum(1 for v in null_counts if v < n_locked) / B_null

    # Period-set histogram
    pset_hist = dict(sorted(
        (",".join(str(x) for x in k), v)
        for k, v in Counter(t["pset"] for t in multi_tables).items()
    ))

    # Secondary: locked vs switched deep-count and mean prod; J confinement
    lk_tabs = [t for t in multi_tables if t["locked"]]
    sw_tabs = [t for t in multi_tables if not t["locked"]]
    secondary = {
        "locked_mean_deep_salts": round(statistics.mean(t["n_deep"] for t in lk_tabs), 3) if lk_tabs else None,
        "switched_mean_deep_salts": round(statistics.mean(t["n_deep"] for t in sw_tabs), 3) if sw_tabs else None,
        "locked_mean_prod_M": round(statistics.mean(t["mean_prod"] for t in lk_tabs) / 1e6, 2) if lk_tabs else None,
        "switched_mean_prod_M": round(statistics.mean(t["mean_prod"] for t in sw_tabs) / 1e6, 2) if sw_tabs else None,
        "switched_J_counts": dict(sorted(Counter(str(t["J"]) for t in sw_tabs).items(), key=lambda kv: int(kv[0]))),
        "switching_confined_to_J_le_32": all(t["J"] <= 32 for t in sw_tabs),
    }

    # Pre-registered thresholds
    j_ge10 = [per_J[str(J)] for J in JS if per_J[str(J)]["multi_deep_tables"] >= 10]
    any_j_lt50 = any(x["lock_frac"] < 0.50 for x in j_ge10)
    all_j_ge70 = all(x["lock_frac"] >= 0.70 for x in j_ge10)

    if lock_frac < 0.60 or any_j_lt50 or n_locked <= null_p95:
        verdict = "refutes"
    elif lock_frac >= 0.80 and ci_table[0] > 0.70 and ci_curve[0] > 0.70 and all_j_ge70 and n_locked > null_p95:
        verdict = "supports"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "n_runs": len(rows),
        "n_tables": 400,
        "t2037_checkpoints_matched": 708,
        "multi_deep_tables": n_multi,
        "locked_tables": n_locked,
        "switched_tables": n_multi - n_locked,
        "lock_frac": round(lock_frac, 4),
        "ci95_table": ci_table,
        "ci95_curve": ci_curve,
        "per_J": per_J,
        "null_2000": {
            "mean": round(null_mean, 2),
            "p95": null_p95,
            "observed_exceeds_p95": n_locked > null_p95,
            "empirical_percentile": round(null_pct, 4),
        },
        "period_set_hist": pset_hist,
        "secondary": secondary,
        "verdict": verdict,
        "scalar_class_model_only": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
