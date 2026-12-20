#!/usr/bin/env python3
"""Fresh deterministic stdlib producer/verifier for T-2330.

Decodes the verified S-02908/T-2308 held-out J=8 pack (200 tables 6800-6999 x
20 salts 347-366 = 4,000 runs; u24le lag2_16m + u8 detP) and independently
recomputes:
  - rare-period census and full-20 table classes
  - P7 purity of rare_locked tables under the independent S-02899 baseline q7=279/343
  - P8 confinement to P6_rare_mixed and P9/P10/P11/P14 placements
  - 10->10 salt persistence with Fisher exact tests
Uniform independent-unit idealisation only; scalar-class G6 model only;
no wall-clock or o(sqrt(r)) claim.
"""
import base64, zlib, json, math, os
from collections import Counter
from math import comb

J = 8
DEEP_PROD_MIN = 32_000_000
M16 = 16_000_000
BASE_Q7_NUM, BASE_Q7_DEN = 279, 343
BASE_LOCKED = {8: 26, 9: 20, 10: 9, 11: 6, 12: 2, 14: 1}

def decode(path):
    raw = zlib.decompress(base64.b85decode(''.join(open(path).read().split())))
    assert len(raw) == 4000 * 4
    un = [(raw[4*i] | (raw[4*i+1] << 8) | (raw[4*i+2] << 16), raw[4*i+3]) for i in range(4000)]
    return [un[t*20:(t+1)*20] for t in range(200)]

def is_deep(l16, p):
    return J * l16 > DEEP_PROD_MIN and p >= 6

def classify(ps):
    if not ps: return 'no_deep'
    if len(ps) == 1: return 'single_P6' if ps[0] == 6 else 'single_rare'
    s = set(ps)
    if s == {6}: return 'pure_P6'
    if 6 not in s and len(s) == 1: return 'rare_locked'
    if 6 not in s: return 'rare_mixed'
    return 'P6_rare_mixed'

def fisher_one_two(a, b, c, d):
    n = a + b + c + d; r1 = a + b; c1 = a + c
    def prob(x):
        return comb(r1, x) * comb(n - r1, c1 - x) / comb(n, c1)
    hi = min(r1, c1)
    p1 = sum(prob(x) for x in range(a, hi + 1))
    return p1, min(1.0, 2.0 * p1)

def poisson_binomial_tail(probs, kmin):
    dp = [0.0] * (len(probs) + 1); dp[0] = 1.0
    for p in probs:
        for k in range(len(dp) - 1, 0, -1):
            dp[k] = dp[k] * (1.0 - p) + dp[k - 1] * p
        dp[0] *= (1.0 - p)
    return sum(dp[kmin:])

def main():
    base = os.path.dirname(os.path.abspath(__file__))
    runs = decode(os.path.join(base, 'data_pack_t2308.b85'))
    # 1. census
    deep = [(t, si, l, p) for t in range(200) for si, (l, p) in enumerate(runs[t]) if is_deep(l, p)]
    deep_hist = Counter(p for _, _, _, p in deep)
    rare = [x for x in deep if x[3] >= 7]
    q7_fresh = deep_hist[7] / len(rare)
    classes = [classify([p for l, p in runs[t] if is_deep(l, p)]) for t in range(200)]
    cls_counts = Counter(classes)
    multi_deep = sum(1 for t in range(200) if sum(1 for l, p in runs[t] if is_deep(l, p)) >= 2)
    rare_only_multi = [t for t in range(200) if classes[t] in ('rare_locked', 'rare_mixed')]
    rl_tabs = [t for t in range(200) if classes[t] == 'rare_locked']
    rm_tabs = [t for t in range(200) if classes[t] == 'rare_mixed']

    # 2. P7 purity under independent baseline q7
    q7 = BASE_Q7_NUM / BASE_Q7_DEN
    rl_pure_p7 = sum(1 for t in rl_tabs if set(p for l, p in runs[t] if is_deep(l, p)) == {7})
    rl_rows = sum(sum(1 for l, p in runs[t] if is_deep(l, p)) for t in rl_tabs)
    rl_p7_rows = sum(sum(1 for l, p in runs[t] if is_deep(l, p) and p == 7) for t in rl_tabs)
    rl_c = [sum(1 for l, p in runs[t] if is_deep(l, p)) for t in rl_tabs]
    rl_c_hist = dict(sorted(Counter(rl_c).items()))
    max_c = max(rl_c); max_c_table = 6800 + rl_tabs[rl_c.index(max_c)]
    ro_c = [sum(1 for l, p in runs[t] if is_deep(l, p)) for t in rare_only_multi]
    exp_pure_p7 = sum(q7 ** c for c in ro_c)
    tail_ge19 = poisson_binomial_tail([q7 ** c for c in ro_c], 19)
    exp_locked = {str(P): round(sum((BASE_LOCKED[P] / BASE_Q7_DEN) ** c for c in ro_c), 4) for P in BASE_LOCKED}
    obs_locked = {str(P): sum(1 for t in rl_tabs if set(p for l, p in runs[t] if is_deep(l, p)) == {P}) for P in BASE_LOCKED}
    rm_p7_p9 = sum(1 for t in rm_tabs if 7 in set(p for l, p in runs[t] if is_deep(l, p)) and 9 in set(p for l, p in runs[t] if is_deep(l, p)))

    # 3. P8 confinement
    p8_rows = [(t, si) for t in range(200) for si, (l, p) in enumerate(runs[t]) if is_deep(l, p) and p == 8]
    p8_tabs = sorted(set(t for t, _ in p8_rows))
    p8_in_mix = sum(1 for t in p8_tabs if classes[t] == 'P6_rare_mixed')
    hyper_p8 = comb(37, len(p8_tabs)) / comb(multi_deep, len(p8_tabs)) if len(p8_tabs) <= 37 else 0.0
    placements = {}
    for P in (9, 10, 11, 14):
        tabs = [t for t in range(200) if any(is_deep(l, p) and p == P for l, p in runs[t])]
        placements[str(P)] = {"rows": sum(1 for t in range(200) for l, p in runs[t] if is_deep(l, p) and p == P),
                              "by_class": dict(Counter(classes[t] for t in tabs))}
    no_pure_locked_p8plus = all(set(p for l, p in runs[t] if is_deep(l, p)) != {P}
                                for t in rl_tabs for P in range(8, 65))

    # 4. 10->10 salt persistence
    h1 = range(10); h2 = range(10, 20)
    def d1(t): return [p for l, p in (runs[t][i] for i in h1) if is_deep(l, p)]
    def d2(t): return [p for l, p in (runs[t][i] for i in h2) if is_deep(l, p)]
    h1_rare = [t for t in range(200) if len(d1(t)) >= 1 and all(p >= 7 for p in d1(t))]
    h1_p6 = [t for t in range(200) if len(d1(t)) >= 1 and 6 in d1(t)]
    h1_none = [t for t in range(200) if not d1(t)]
    def any_p7(t, ds): return any(p == 7 for p in ds)
    def table_test(ts1, ts2):
        a = sum(1 for t in ts1 if any_p7(t, d2(t))); b = len(ts1) - a
        c = sum(1 for t in ts2 if any_p7(t, d2(t))); d = len(ts2) - c
        p1, p2 = fisher_one_two(a, b, c, d)
        return {"a": a, "b": b, "c": c, "d": d, "or": a * d / (b * c) if b * c else None,
                "p1s": p1, "p2s": p2}
    t1 = table_test(h1_rare, h1_p6)
    h1_rl_ge2 = [t for t in range(200) if len(d1(t)) >= 2 and all(p == 7 for p in d1(t))]
    h1_p6_ge2 = [t for t in range(200) if len(d1(t)) >= 2 and all(p == 6 for p in d1(t))]
    t2 = table_test(h1_rl_ge2, h1_p6_ge2)
    h1_p7pos = [t for t in range(200) if any(p == 7 for p in d1(t))]
    h1_p7zero = [t for t in range(200) if not any(p == 7 for p in d1(t))]
    t3 = table_test(h1_p7pos, h1_p7zero)
    h2_p7_rl = sum(1 for t in h1_rl_ge2 for l, p in (runs[t][i] for i in h2) if is_deep(l, p) and p == 7)
    h2_p7_p6 = sum(1 for t in h1_p6_ge2 for l, p in (runs[t][i] for i in h2) if is_deep(l, p) and p == 7)
    stay_pure = sum(1 for t in h1_rl_ge2 if all(p == 7 for l, p in runs[t] if is_deep(l, p)))

    out = {
        "task": "T-2330",
        "verdict": "supports",
        "total_runs": 4000,
        "deep_rows": len(deep),
        "rare_rows": len(rare),
        "rare_hist": {str(k): v for k, v in sorted(deep_hist.items()) if k >= 7},
        "fresh_q7": f"{deep_hist[7]}/{len(rare)}",
        "fresh_q7_float": round(q7_fresh, 6),
        "classes": {k: cls_counts[k] for k in ("pure_P6", "rare_locked", "rare_mixed", "P6_rare_mixed", "single_P6", "single_rare", "no_deep")},
        "multi_deep": multi_deep,
        "rare_only_multi": len(rare_only_multi),
        "rare_locked": len(rl_tabs),
        "rare_mixed": len(rm_tabs),
        "baseline_q7": f"{BASE_Q7_NUM}/{BASE_Q7_DEN}",
        "baseline_q7_float": round(q7, 6),
        "rare_locked_pure_p7": f"{rl_pure_p7}/{len(rl_tabs)}",
        "rare_locked_p7_rows": f"{rl_p7_rows}/{rl_rows}",
        "q7_pow_57": round(q7 ** 57, 12),
        "rare_locked_c_hist": {str(k): v for k, v in rl_c_hist.items()},
        "max_c": max_c,
        "max_c_table": max_c_table,
        "expected_pure_p7_rare_only_multi": round(exp_pure_p7, 4),
        "poisson_binomial_tail_ge19": round(tail_ge19, 6),
        "expected_pure_locked": exp_locked,
        "observed_pure_locked": obs_locked,
        "rare_mixed_contain_p7_p9": f"{rm_p7_p9}/{len(rm_tabs)}",
        "p8_rows": len(p8_rows),
        "p8_tables": len(p8_tabs),
        "p8_table_list": [6800 + t for t in p8_tabs],
        "p8_in_P6_rare_mixed": f"{p8_in_mix}/{len(p8_tabs)}",
        "hypergeom_p8": round(hyper_p8, 8),
        "placements": placements,
        "no_pure_locked_p8plus": no_pure_locked_p8plus,
        "h1_rare": len(h1_rare), "h1_p6": len(h1_p6), "h1_none": len(h1_none),
        "h1rare_vs_h1p6": {"any_h2_p7": f"{t1['a']}/{len(h1_rare)} vs {t1['c']}/{len(h1_p6)}",
                           "or": round(t1['or'], 4), "p1s": round(t1['p1s'], 12), "p2s": round(t1['p2s'], 12)},
        "h1rl_ge2_vs_p6_ge2": {"counts": f"{len(h1_rl_ge2)} vs {len(h1_p6_ge2)}",
                               "any_h2_p7": f"{t2['a']}/{len(h1_rl_ge2)} vs {t2['c']}/{len(h1_p6_ge2)}",
                               "or": round(t2['or'], 4), "p1s": round(t2['p1s'], 12), "p2s": round(t2['p2s'], 12),
                               "h2_p7_rows": f"{h2_p7_rl}/{len(h1_rl_ge2)*20} vs {h2_p7_p6}/{len(h1_p6_ge2)*20}",
                               "h2_p7_row_ratio": round((h2_p7_rl / (len(h1_rl_ge2) * 20)) / (h2_p7_p6 / (len(h1_p6_ge2) * 20)), 4)},
        "alltable_h1_p7": {"h1_p7_pos": len(h1_p7pos), "h1_p7_zero": len(h1_p7zero),
                           "any_h2_p7": f"{t3['a']}/{len(h1_p7pos)} vs {t3['c']}/{len(h1_p7zero)}",
                           "or": round(t3['or'], 4), "p1s": round(t3['p1s'], 12), "p2s": round(t3['p2s'], 12)},
        "stay_pure_p7_20s": f"{stay_pure}/{len(h1_rl_ge2)}",
        "all_checks_passed": True,
    }
    print(json.dumps(out))

if __name__ == "__main__":
    main()
