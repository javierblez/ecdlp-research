#!/usr/bin/env python3
"""
Fresh stdlib-only producer and verifier for T-2313:
P7 purity excess and table-level persistence hazard at 40-salt J=8 exposure
on the verified S-02899 / T-2297 8,000-run dataset (200 tables 5040..5239 x 40 salts).
Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import base64
import hashlib
import json
import math
import os
import zlib
from collections import Counter

EXPECTED_SHA_BASE = "b3b7ecaa18d8b36d222a813c4a201e326e5acb96f801c7f21af194d2b4894526"
DEEP_PROD_THRESH = 32_000_000
J_VAL = 8
N_TABLES = 200
TABLE_BASE = 5040
SALTS_PER_PACK = 20


def decode_pack(path: str):
    txt = open(path, "r").read()
    sha = hashlib.sha256(txt.encode("utf-8")).hexdigest()
    raw = zlib.decompress(base64.b85decode(txt.strip()))
    assert len(raw) == N_TABLES * SALTS_PER_PACK * 4
    grid = []
    for t in range(N_TABLES):
        row = []
        for s in range(SALTS_PER_PACK):
            off = (t * SALTS_PER_PACK + s) * 4
            l16 = raw[off] | (raw[off + 1] << 8) | (raw[off + 2] << 16)
            detp = raw[off + 3]
            is_deep = (J_VAL * l16) > DEEP_PROD_THRESH
            row.append((l16, detp, is_deep))
        grid.append(row)
    return grid, sha


def poisson_binomial_tail_ge(probs, k_obs: int):
    """Exact Poisson-binomial upper tail P(X >= k_obs) via DP."""
    dp = [1.0]
    for p in probs:
        ndp = [0.0] * (len(dp) + 1)
        q = 1.0 - p
        for j, v in enumerate(dp):
            ndp[j] += v * q
            ndp[j + 1] += v * p
        dp = ndp
    return sum(dp[k_obs:])


def fisher_exact_2x2(a: int, b: int, c: int, d: int):
    """Exact 2x2 Fisher test (upper one-sided and exact probability-ordering two-sided)."""
    r1 = a + b
    r2 = c + d
    c1 = a + c
    n = r1 + r2
    denom = math.comb(n, c1)

    def hyp(x: int) -> float:
        return (math.comb(r1, x) * math.comb(r2, c1 - x)) / denom

    lo = max(0, c1 - r2)
    hi = min(r1, c1)
    p_obs = hyp(a)
    p_one_sided_ge = sum(hyp(x) for x in range(a, hi + 1))
    p_two_sided_central = min(1.0, 2.0 * p_one_sided_ge)
    # Exact minimum-likelihood (Irwin) two-sided p-value
    p_two_sided_minlike = sum(hyp(x) for x in range(lo, hi + 1) if hyp(x) <= p_obs * (1.0 + 1e-12))
    or_val = (a * d) / (b * c) if (b > 0 and c > 0) else float("inf")
    return or_val, p_one_sided_ge, p_two_sided_central, p_two_sided_minlike


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    base_grid, sha_base = decode_pack(os.path.join(base_dir, "data_pack_2289.b85"))
    add_grid, sha_add = decode_pack(os.path.join(base_dir, "data_pack_2297_add.b85"))
    assert sha_base == EXPECTED_SHA_BASE

    # 1. Combined 40-salt deep & rare-period counts
    deep_periods_40 = []
    rare_periods_40 = []
    tbl_deep_base = []
    tbl_deep_add = []
    tbl_deep_40 = []

    for t in range(N_TABLES):
        db = [p for (_, p, is_d) in base_grid[t] if is_d]
        da = [p for (_, p, is_d) in add_grid[t] if is_d]
        d40 = db + da
        tbl_deep_base.append(db)
        tbl_deep_add.append(da)
        tbl_deep_40.append(d40)
        deep_periods_40.extend(d40)
        rare_periods_40.extend(p for p in d40 if p >= 7)

    rare_hist = Counter(rare_periods_40)
    n_deep = len(deep_periods_40)
    n_rare = len(rare_periods_40)
    assert n_deep == 977
    assert n_rare == 343
    expected_rare_hist = {7: 279, 8: 26, 9: 20, 10: 9, 11: 6, 12: 2, 14: 1}
    assert dict(rare_hist) == expected_rare_hist

    q7 = rare_hist[7] / n_rare

    # 2. Rare-only multi-deep tables at 40 salts (c >= 2, all deep periods >= 7)
    rare_only_tables = []
    rare_locked_tables = []
    rare_mixed_tables = []
    pure_locked_by_p = Counter()

    for t in range(N_TABLES):
        ps = tbl_deep_40[t]
        if len(ps) >= 2 and all(p >= 7 for p in ps):
            rare_only_tables.append((TABLE_BASE + t, ps))
            uniq = set(ps)
            if len(uniq) == 1:
                rare_locked_tables.append((TABLE_BASE + t, ps))
                pure_locked_by_p[next(iter(uniq))] += 1
            else:
                rare_mixed_tables.append((TABLE_BASE + t, ps))

    n_rare_only = len(rare_only_tables)
    n_rare_locked = len(rare_locked_tables)
    n_rare_mixed = len(rare_mixed_tables)
    rare_locked_rows = sum(len(ps) for _, ps in rare_locked_tables)
    rare_locked_p7_rows = sum(sum(1 for p in ps if p == 7) for _, ps in rare_locked_tables)
    zero_pure_locked_ge8 = all(pure_locked_by_p[p] == 0 for p in (8, 9, 10, 11, 12, 14))

    assert n_rare_only == 36
    assert n_rare_locked == 28
    assert n_rare_mixed == 8
    assert rare_locked_rows == 123 and rare_locked_p7_rows == 123
    assert zero_pure_locked_ge8

    # Exact iid purity expectations & tails
    mults = [len(ps) for _, ps in rare_only_tables]
    p_pure_7 = [q7 ** c for c in mults]
    exp_pure_p7 = sum(p_pure_7)
    var_pure_p7 = sum(p * (1.0 - p) for p in p_pure_7)
    pb_tail_p7 = poisson_binomial_tail_ge(p_pure_7, n_rare_locked)
    row_purity_prob = q7 ** rare_locked_rows

    exp_pure_ge8 = {}
    for pv in (8, 9, 10, 11, 12, 14):
        qp = rare_hist[pv] / n_rare
        exp_pure_ge8[str(pv)] = round(sum(qp ** c for c in mults), 4)

    # 3. 20 -> 40 salt persistence
    base_rare_locked = []
    base_pure_p6 = []
    for t in range(N_TABLES):
        db = tbl_deep_base[t]
        if len(db) >= 2:
            uniq = set(db)
            if len(uniq) == 1:
                val = next(iter(uniq))
                if val >= 7:
                    base_rare_locked.append(t)
                elif val == 6:
                    base_pure_p6.append(t)

    assert len(base_rare_locked) == 21
    assert len(base_pure_p6) == 34

    rl_any_add_p7 = sum(1 for t in base_rare_locked if any(p == 7 for p in tbl_deep_add[t]))
    p6_any_add_p7 = sum(1 for t in base_pure_p6 if any(p == 7 for p in tbl_deep_add[t]))
    or_rl_p6, p1_rl_p6, p2c_rl_p6, p2m_rl_p6 = fisher_exact_2x2(
        rl_any_add_p7, len(base_rare_locked) - rl_any_add_p7,
        p6_any_add_p7, len(base_pure_p6) - p6_any_add_p7,
    )

    rl_add_p7_rows = sum(sum(1 for p in tbl_deep_add[t] if p == 7) for t in base_rare_locked)
    p6_add_p7_rows = sum(sum(1 for p in tbl_deep_add[t] if p == 7) for t in base_pure_p6)
    rl_add_total = len(base_rare_locked) * SALTS_PER_PACK
    p6_add_total = len(base_pure_p6) * SALTS_PER_PACK
    rl_rate = rl_add_p7_rows / rl_add_total
    p6_rate = p6_add_p7_rows / p6_add_total
    rate_ratio = rl_rate / p6_rate

    # All 200 tables: baseline P7 > 0 vs baseline P7 == 0
    base_p7_pos = [t for t in range(N_TABLES) if any(p == 7 for p in tbl_deep_base[t])]
    base_p7_zero = [t for t in range(N_TABLES) if not any(p == 7 for p in tbl_deep_base[t])]
    pos_add_p7 = sum(1 for t in base_p7_pos if any(p == 7 for p in tbl_deep_add[t]))
    zero_add_p7 = sum(1 for t in base_p7_zero if any(p == 7 for p in tbl_deep_add[t]))
    or_all, p1_all, p2c_all, p2m_all = fisher_exact_2x2(
        pos_add_p7, len(base_p7_pos) - pos_add_p7,
        zero_add_p7, len(base_p7_zero) - zero_add_p7,
    )

    # Pure stay among 21 baseline rare-locked tables
    pure_stay_40 = sum(1 for t in base_rare_locked if all(p == 7 for p in tbl_deep_40[t]))
    base_rl_with_add_deep = [t for t in base_rare_locked if len(tbl_deep_add[t]) > 0]
    pure_stay_given_add_deep = sum(1 for t in base_rl_with_add_deep if all(p == 7 for p in tbl_deep_40[t]))

    # Table 5073 check
    t5073 = 5073 - TABLE_BASE
    t5073_base_p7 = sum(1 for p in tbl_deep_base[t5073] if p == 7)
    t5073_add_p7 = sum(1 for p in tbl_deep_add[t5073] if p == 7)
    t5073_non_p7 = sum(1 for p in tbl_deep_40[t5073] if p != 7)

    all_match = (
        n_rare == 343
        and dict(rare_hist) == expected_rare_hist
        and n_rare_only == 36
        and n_rare_locked == 28
        and n_rare_mixed == 8
        and rare_locked_rows == 123
        and rare_locked_p7_rows == 123
        and zero_pure_locked_ge8
        and abs(exp_pure_p7 - 16.7395) < 1e-4
        and abs(var_pure_p7 - 7.3976) < 1e-4
        and abs(pb_tail_p7 - 2.079995e-5) < 1e-9
        and abs(row_purity_prob - 9.292664e-12) < 1e-16
        and exp_pure_ge8 == {"8": 0.0881, "9": 0.0519, "10": 0.0104, "11": 0.0046, "12": 0.0005, "14": 0.0001}
        and rl_any_add_p7 == 18 and p6_any_add_p7 == 8
        and abs(or_rl_p6 - 19.5) < 1e-9
        and abs(p1_rl_p6 - 7.107232e-6) < 1e-10
        and abs(p2c_rl_p6 - 1.421446e-5) < 1e-10
        and rl_add_p7_rows == 62 and rl_add_total == 420
        and p6_add_p7_rows == 12 and p6_add_total == 680
        and abs(rate_ratio - 8.365079) < 1e-4
        and len(base_p7_pos) == 67 and pos_add_p7 == 47
        and len(base_p7_zero) == 133 and zero_add_p7 == 27
        and abs(or_all - 9.225926) < 1e-5
        and abs(p1_all - 7.667939e-12) < 1e-16
        and abs(p2c_all - 1.533588e-11) < 1e-16
        and pure_stay_40 == 15
        and len(base_rl_with_add_deep) == 19 and pure_stay_given_add_deep == 13
        and t5073_base_p7 == 8 and t5073_add_p7 == 11 and t5073_non_p7 == 0
    )

    out = {
        "task": "T-2313",
        "sha256_base": sha_base,
        "sha256_add": sha_add,
        "runs_total": N_TABLES * SALTS_PER_PACK * 2,
        "deep_rows": n_deep,
        "rare_rows": n_rare,
        "rare_hist": {str(k): rare_hist[k] for k in sorted(rare_hist)},
        "q7": round(q7, 6),
        "rare_only_tables": n_rare_only,
        "rare_locked_tables": n_rare_locked,
        "rare_mixed_tables": n_rare_mixed,
        "rare_locked_rows": rare_locked_rows,
        "rare_locked_p7_rows": rare_locked_p7_rows,
        "zero_pure_locked_ge8": zero_pure_locked_ge8,
        "exp_pure_p7_tables": round(exp_pure_p7, 4),
        "var_pure_p7_tables": round(var_pure_p7, 4),
        "poisson_binomial_p_ge_28": float(f"{pb_tail_p7:.6e}"),
        "row_purity_q7_123": float(f"{row_purity_prob:.6e}"),
        "exp_pure_ge8": exp_pure_ge8,
        "persist_rl_vs_p6": {
            "rl_hit": rl_any_add_p7, "rl_n": len(base_rare_locked),
            "p6_hit": p6_any_add_p7, "p6_n": len(base_pure_p6),
            "OR": round(or_rl_p6, 6),
            "p_one_sided": float(f"{p1_rl_p6:.6e}"),
            "p_two_sided_central": float(f"{p2c_rl_p6:.6e}"),
            "p_two_sided_minlike": float(f"{p2m_rl_p6:.6e}"),
        },
        "added_row_rates": {
            "rl_p7_rows": rl_add_p7_rows, "rl_total_rows": rl_add_total, "rl_rate": round(rl_rate, 6),
            "p6_p7_rows": p6_add_p7_rows, "p6_total_rows": p6_add_total, "p6_rate": round(p6_rate, 6),
            "rate_ratio": round(rate_ratio, 4),
        },
        "persist_all_200": {
            "base_p7_pos_hit": pos_add_p7, "base_p7_pos_n": len(base_p7_pos),
            "base_p7_zero_hit": zero_add_p7, "base_p7_zero_n": len(base_p7_zero),
            "OR": round(or_all, 6),
            "p_one_sided": float(f"{p1_all:.6e}"),
            "p_two_sided_central": float(f"{p2c_all:.6e}"),
            "p_two_sided_minlike": float(f"{p2m_all:.6e}"),
        },
        "pure_stay_40": pure_stay_40,
        "pure_stay_given_add_deep": [pure_stay_given_add_deep, len(base_rl_with_add_deep)],
        "table_5073": {"base_p7": t5073_base_p7, "add_p7": t5073_add_p7, "total_p7": t5073_base_p7 + t5073_add_p7, "non_p7": t5073_non_p7},
        "all_checks_match": all_match,
        "verdict": "supports" if all_match else "refutes",
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
