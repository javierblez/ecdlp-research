#!/usr/bin/env python3
"""T-1875 reproduce script (stdlib only, deterministic, < 120 s).

Works on the shipped stratified subsample t1875_subsample.tsv (600 lines =
100 of the 200 curves per size at 36/40/44 bits, both arms, 20 targets each;
the first two targets carry the recovered scalar n:kout as [k]P == Q evidence;
the full 24000-solve dataset and curve manifests are in the linked PR
https://github.com/javierblez/ecdlp-research/pull/2393, and the curve
manifests cm_curves*.json ship alongside).

Recomputes the variance decomposition and curves-needed table on the
subsample, re-verifies 1200 recovered scalars by the independent [k]P == Q
check, cross-checks the subsample means against the archived full-data
headline (from all 200 curves per size), and prints
ECDLP_RESULT_JSON {...} with reproduce_ok on the final line.
"""
import json, math, sys
from collections import defaultdict

HERE = '.'
Z = 1.959963984540054
FULL_MEAN = {(36, 6): 0.5145, (40, 6): 0.5012, (44, 6): 0.5173,
             (36, 2): 0.9034, (40, 2): 0.8971, (44, 2): 0.8901}


def eadd(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        l = 3 * x1 * x1 % p * pow(2 * y1, -1, p) % p
    else:
        l = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)


def emul(k, P, p):
    if k == 0:
        return None
    R = None
    A = P
    while k:
        if k & 1:
            R = eadd(R, A, p)
        A = eadd(A, A, p)
        k >>= 1
    return R


def main():
    curves_all = {}
    for bits in (36, 40, 44):
        curves_all[bits] = json.load(open('%s/cm_curves%d.json' % (HERE, bits)))['curves']

    spot = 0
    spot_bad = 0
    data = defaultdict(lambda: defaultdict(list))
    for l in open(HERE + '/t1875_subsample.tsv'):
        t = l.split()
        bits, ci, A = int(t[0]), int(t[1]), int(t[2])
        c = curves_all[bits][ci]
        p, P = c['p'], tuple(c['P'])
        ok = True
        for pair in t[3:5]:
            ns, ks = pair.split(':')
            n, k = int(ns), int(ks)
            Q = emul(n, P, p)
            if Q is None or emul(k, P, p) != Q:
                ok = False
        if ok:
            spot += 1
        else:
            spot_bad += 1
        data[(bits, A)][ci] = [int(x) / math.sqrt(c['r']) for x in t[5:]]

    summary = {}
    for bits in (36, 40, 44):
        res = {}
        for A in (6, 2):
            s = data[(bits, A)]
            T = min(len(v) for v in s.values())
            C = len(s)
            cmeans = [sum(v[:T]) / T for v in s.values()]
            grand = sum(cmeans) / C
            msb = T * sum((m - grand) ** 2 for m in cmeans) / (C - 1)
            ssw = 0.0
            for v in s.values():
                m = sum(v[:T]) / T
                ssw += sum((x - m) ** 2 for x in v[:T])
            msw = ssw / (C * (T - 1))
            s2b = max(0.0, (msb - msw) / T)
            s2w = msw
            icc = s2b / (s2b + s2w) if s2b + s2w > 0 else 0.0
            need = {}
            for pct in (1.0, 2.0, 5.0):
                se_rel = pct / 100.0 / Z
                need['%spct' % pct] = round((s2b + s2w / T) / (grand * grand * se_rel * se_rel), 1)
            se20 = math.sqrt(s2b / 20 + s2w / 400)
            res['A%d' % A] = dict(C=C, T=T, mean=round(grand, 4), icc=round(icc, 5),
                                  s2b=round(s2b, 6), s2w=round(s2w, 6), curves_needed=need,
                                  res20_curves_pct=round(100 * Z * se20 / grand, 2))
        c6, c2 = data[(bits, 6)], data[(bits, 2)]
        common = sorted(set(c6) & set(c2))
        T = min(min(len(c6[k]), len(c2[k])) for k in common)
        dmeans = [sum(c6[k][:T]) / T - sum(c2[k][:T]) / T for k in common]
        m6 = sum(sum(c6[k][:T]) / T for k in common) / len(common)
        m2 = sum(sum(c2[k][:T]) / T for k in common) / len(common)
        md = sum(dmeans) / len(dmeans)
        sdd = math.sqrt(sum((d - md) ** 2 for d in dmeans) / (len(dmeans) - 1))
        res['paired'] = dict(ratio=round(m6 / m2, 4), sd_paired_diff=round(sdd, 4),
                             paired_res_20curves_pct=round(100 * Z * sdd / math.sqrt(20) / m6, 2))
        summary[str(bits)] = res

    consistent = all(abs(summary[str(b)]['A%d' % a]['mean'] - FULL_MEAN[(b, a)]) < 0.02
                     for b in (36, 40, 44) for a in (6, 2))
    n_solves = sum(len(v) for s in data.values() for v in s.values())
    out = {
        'task': 'T-1875',
        'dataset': 'stratified subsample: 100 of 200 curves per size; full 24000-solve dataset in PR 2393',
        'solves_in_subsample': n_solves,
        'scalar_checks': {'checked': spot, 'failed': spot_bad},
        'summary': summary,
        'subsample_consistent_with_full_data': consistent,
    }
    ok = (spot_bad == 0 and spot == 600 and n_solves == 12000 and consistent)
    out['reproduce_ok'] = ok
    print("ECDLP_RESULT_JSON: " + json.dumps(out))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
