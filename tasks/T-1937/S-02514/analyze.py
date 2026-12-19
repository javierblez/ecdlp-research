#!/usr/bin/env python3
"""T-1937 analysis and verifier.

Everything is a parameter-free prediction: S-02477 derives the lag-2 formation rate of a folded
walk as 1/(A*J), so with no escape the absorption time is geometric with mean A*J and the
survival law is S(n) = exp(-n/(A*J)), that is c_A = 1/A and c_6/c_2 = 1/3.  Nothing below is
fitted; the fitted rate is reported only as a check against the derived one.
"""
import json, math, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))

rows = []
for line in open(os.path.join(HERE, 'walk.tsv')):
    t = line.rstrip('\n').split('\t')
    if len(t) != 7: continue
    rows.append((int(t[0]), int(t[1]), int(t[2]), int(t[3]), int(t[4]), t[5], int(t[6])))
# dedupe on (A, bits, J, trial)
seen = {}
for r_ in rows: seen[(r_[0], r_[1], r_[2], r_[3])] = r_
rows = list(seen.values())

cells = {}
for A, bits, J, trial, step, kind, cap in rows:
    cells.setdefault((A, bits, J), []).append((step, kind, cap))

def ks_exp(steps, mean, cap):
    """KS of the uncensored sample against Exp(mean) truncated at cap, no fitted parameter"""
    n = len(steps); xs = sorted(steps)
    Fcap = 1 - math.exp(-cap / mean)
    d = 0.0
    for k, x in enumerate(xs):
        F = (1 - math.exp(-x / mean)) / Fcap
        d = max(d, abs(F - k / n), abs((k + 1) / n - F))
    return d

def boot_ks_null(n, mean, cap, reps=200, seed=3):
    rng = random.Random(seed); out = []
    Fcap = 1 - math.exp(-cap / mean)
    for _ in range(reps):
        s = []
        while len(s) < n:
            v = -mean * math.log(1 - rng.random() * Fcap)
            s.append(v)
        out.append(ks_exp(s, mean, cap))
    out.sort(); return out

def cluster_boot_rate(cell, reps=400, seed=5):
    """95% interval for the MLE rate, resampling the 20 curves (30 trials each)"""
    rng = random.Random(seed)
    by_curve = {}
    for idx, (step, kind, cap) in enumerate(cell):
        by_curve.setdefault(idx // 30, []).append((step, kind))
    keys = list(by_curve); out = []
    for _ in range(reps):
        tot = ev = 0
        for _ in range(len(keys)):
            for (step, kind) in by_curve[keys[rng.randrange(len(keys))]]:
                tot += step
                if kind != 'censored': ev += 1
        if ev: out.append(ev / tot)
    out.sort()
    return out[int(0.025 * len(out))], out[int(0.975 * len(out))]

report = {}
for (A, bits, J), cell in sorted(cells.items()):
    cap = cell[0][2]
    steps = [s for s, k, c in cell if k != 'censored']
    cens = sum(1 for s, k, c in cell if k == 'censored')
    kinds = {}
    for s, k, c in cell: kinds[k] = kinds.get(k, 0) + 1
    # period breakdown: p1 is a fixed point, p2 the absorbing 2-cycle, the rest longer cycles
    per = {}
    for s, k, c in cell:
        if k.startswith('p'): per[int(k[1:])] = per.get(int(k[1:]), 0) + 1
    n_all = len(cell)
    p2 = per.get(2, 0); p1 = per.get(1, 0)
    longer = sum(v for kk, v in per.items() if kk > 2)
    # the rate of period-2 entry alone, which is the quantity S-02477 derives
    t2 = sum(s for s, k, c in cell)
    rate2_only = p2 / t2
    total_time = sum(s for s, k, c in cell)
    rate_mle = len(steps) / total_time            # exponential MLE with right censoring
    lo, hi = cluster_boot_rate(cell)
    pred_rate = 1.0 / (A * J)
    d = ks_exp(steps, A * J, cap)
    null = boot_ks_null(len(steps), A * J, cap)
    pval = sum(1 for v in null if v >= d) / len(null)
    # survival at one, two and three mean lifetimes, measured against exp(-k)
    surv = {}
    for k in (1, 2, 3):
        n_at = sum(1 for s, kk, c in cell if s > k * A * J) / len(cell)
        surv['S_%dmean' % k] = [round(n_at, 4), round(math.exp(-k), 4)]
    report['A%d_%db_J%d' % (A, bits, J)] = {
        'trials': len(cell), 'censored': cens,
        'mean_uncensored': round(sum(steps) / len(steps), 1),
        'pred_mean_AJ': A * J,
        'rate_mle': rate_mle, 'rate_ci': [lo, hi], 'rate_pred': pred_rate,
        'rate_over_pred': round(rate_mle / pred_rate, 4),
        'pred_in_ci': lo <= pred_rate <= hi,
        'c_A': round(rate_mle * J, 4), 'c_A_pred': round(1.0 / A, 4),
        'ks_vs_exp_AJ': round(d, 4),
        'ks_crit95': round(null[int(0.95 * len(null))], 4),
        'ks_p': round(pval, 3),
        'period_hist': dict(sorted(per.items())),
        'frac_period2': round(p2 / n_all, 4), 'frac_period1': round(p1 / n_all, 4),
        'frac_longer': round(longer / n_all, 4),
        'rate_period2_only': rate2_only,
        'rate_period2_over_pred': round(rate2_only / pred_rate, 4),
        **surv,
    }

# c_A pooled per A, and the ratio asked for by criterion 4
cA = {}
for A in (2, 6):
    num = den = 0
    for (a, bits, J), cell in cells.items():
        if a != A: continue
        ev = sum(1 for s, k, c in cell if k != 'censored')
        num += ev / J; den += sum(s for s, k, c in cell) / J / J
    # pooled MLE of c_A from rate = c_A / J : c_A = events / sum(time / J)
    tot_ev = sum(sum(1 for s, k, c in cell if k != 'censored')
                 for (a, b, J), cell in cells.items() if a == A)
    tot_tj = sum(sum(s for s, k, c in cell) / J
                 for (a, b, J), cell in cells.items() if a == A)
    cA[A] = tot_ev / tot_tj

# held-out: predict the published S-02452 success fractions with no fitting
def p_solve_first(r, A, J):
    """P(a Rayleigh solve time beats an Exp(A*J) absorption), closed form"""
    mu = math.sqrt(math.pi * r / (2 * A))
    s = mu / math.sqrt(math.pi / 2)
    lam = 1.0 / (A * J)
    z = lam * s / math.sqrt(2)
    return 1 - lam * s * math.sqrt(math.pi / 2) * math.exp(z * z) * math.erfc(z)

heldout = {}
R24 = 1 << 24
for J in (64, 128, 256, 512):
    heldout['r2^24_A6_J%d' % J] = round(p_solve_first(R24, 6, J), 4)

headline = {
 'cells': len(report), 'trials_total': len(rows),
 'censored_total': sum(v['censored'] for v in report.values()),
 'frac_period2_range': [round(min(v['frac_period2'] for v in report.values()), 4),
                        round(max(v['frac_period2'] for v in report.values()), 4)],
 'frac_longer_range': [round(min(v['frac_longer'] for v in report.values()), 4),
                       round(max(v['frac_longer'] for v in report.values()), 4)],
 'rate_pred_in_ci_cells': sum(1 for v in report.values() if v['pred_in_ci']),
 'ks_pass_cells': sum(1 for v in report.values() if v['ks_p'] > 0.05),
 'mean_ratio_range': [round(min(v['mean_uncensored'] / v['pred_mean_AJ'] for v in report.values()), 4),
                      round(max(v['mean_uncensored'] / v['pred_mean_AJ'] for v in report.values()), 4)],
 'c_2_pooled': round(cA[2], 4), 'c_6_pooled': round(cA[6], 4),
 'c_2_pred': 0.5, 'c_6_pred': round(1/6, 4),
 'c6_over_c2_measured': round(cA[6] / cA[2], 4),
 'c6_over_c2_derived': round((1/6) / 0.5, 4),
 'c6_over_c2_as_stated_in_task': 3,
 'heldout_success_fraction_r2_24_A6': heldout,
 'published_S02452_successes_of_20': {'J64': 0, 'J128': 4, 'J256': 8},
}
print(json.dumps(report, indent=1, sort_keys=True))
print()
print('ECDLP_RESULT_JSON: ' + json.dumps(headline, sort_keys=True))
