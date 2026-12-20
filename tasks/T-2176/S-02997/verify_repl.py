#!/usr/bin/env python3
"""Stdlib verifier for the T-2176 independent replication submission.

Reads shipped artifacts in this directory: specs2176.tsv,
rows2176_repl.lzma.b85 (fresh 2400 rows: lag2_16m u32 + detp u8,
spec-major, salt-inner start0/salt217/salt218),
rows_checkpoints_repl.lzma.b85 + t2037_s0_checkpoints.csv (708 checks),
and the prior data-only packs data_pack_2147.b64 (S-02735/T-2147),
rows2159.lzma.b85+specs2159.tsv (S-02753/T-2159),
rows2164.lzma.b85+specs2164.tsv (S-02748/T-2164).
Recomputes classes (prod=J*lag2_16m; clean<=3.2e6, mild<=32e6, deep>32e6),
per-J and pooled statistics, detP threshold confusion, single vs broken
log(deep_min)-log J fits, fixed-J salt spreads and the pre-registered
(A)-(C) verdict. Prints one compact JSON object on the final line.
"""
import base64, collections, csv, json, lzma, math, os, struct
HERE = os.path.dirname(os.path.abspath(__file__))
JS = [40, 48, 56, 64, 80, 96, 128, 192]
SALTS = ['start0', 'salt217', 'salt218']

def cls_of(prod):
    return 'clean' if prod <= 3_200_000 else ('mild' if prod <= 32_000_000 else 'deep')

def stats(rs):
    n = len(rs); deep = [x for x in rs if x['cls'] == 'deep']
    non = [x for x in rs if x['cls'] != 'deep']
    def conf(thr):
        tp = sum(1 for x in deep if x['det'] >= thr); fp = sum(1 for x in non if x['det'] >= thr)
        return [tp, len(deep) - tp, fp, len(non) - fp]
    out = {'n': n, 'clean': sum(1 for x in rs if x['cls'] == 'clean'),
           'mild': sum(1 for x in rs if x['cls'] == 'mild'), 'deep': len(deep),
           'deep_frac': round(len(deep) / n, 4) if n else None,
           'deep_min': min((x['prod'] for x in deep), default=None),
           'deep_max': max((x['prod'] for x in deep), default=None),
           'nondeep_max': max((x['prod'] for x in non), default=None),
           'in_gap': sum(1 for x in rs if 10_000_000 <= x['prod'] <= 50_000_000)}
    for name, thr in [('ge5', 5), ('ge6', 6), ('ge7', 7), ('gt0', 1)]:
        c = conf(thr); out['conf_' + name] = c
        out['prec_' + name] = round(c[0] / (c[0] + c[2]), 4) if c[0] + c[2] else None
        out['recall_' + name] = round(c[0] / (c[0] + c[1]), 4) if c[0] + c[1] else None
    return out

def ols(X, ys):
    m = len(X[0])
    A = [[sum(X[k][i] * X[k][j] for k in range(len(X))) for j in range(m)] for i in range(m)]
    b = [sum(X[k][i] * ys[k] for k in range(len(X))) for i in range(m)]
    for i in range(m):
        piv = max(range(i, m), key=lambda r: abs(A[r][i]))
        A[i], A[piv] = A[piv], A[i]; b[i], b[piv] = b[piv], b[i]
        for r in range(i + 1, m):
            f = A[r][i] / A[i][i]
            for c in range(i, m): A[r][c] -= f * A[i][c]
            b[r] -= f * b[i]
    coef = [0] * m
    for i in reversed(range(m)):
        coef[i] = (b[i] - sum(A[i][j] * coef[j] for j in range(i + 1, m))) / A[i][i]
    sse = sum((ys[k] - sum(X[k][j] * coef[j] for j in range(m))) ** 2 for k in range(len(X)))
    return coef, math.sqrt(sse / len(ys)), len(ys) * math.log(sse / len(ys)) + 2 * m

def fits(min_by_j):
    pts = [(math.log(J), math.log(v)) for J, v in sorted(min_by_j.items()) if v]
    c1, r1, a1 = ols([[1, x] for x, y in pts], [y for x, y in pts])
    knot = math.log(64)
    c2, r2, a2 = ols([[1, x, max(0.0, x - knot)] for x, y in pts], [y for x, y in pts])
    return {'points': len(pts),
            'single': {'slope': round(c1[1], 4), 'rmse': round(r1, 4), 'aic': round(a1, 2)},
            'broken_knot64': {'slope_below': round(c2[1], 4), 'slope_above': round(c2[1] + c2[2], 4),
                              'rmse': round(r2, 4), 'aic': round(a2, 2)}}

def main():
    # checkpoint validation
    ck = list(csv.DictReader(open(os.path.join(HERE, 't2037_s0_checkpoints.csv'))))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, 'rows_checkpoints_repl.lzma.b85'), 'rb').read()))
    magic, n = struct.unpack_from('<8sQ', rawc, 0); assert magic == b'T2176MC1' and n == 118
    ckrows = {}
    for i in range(118):
        v = struct.unpack_from('<IQQQQQQ', rawc, 16 + i * 52); ckrows[v[0]] = v[1:]
    checks = mism = 0
    for c in ck:
        v = ckrows[int(c['idx'])]
        for j, f in enumerate(['lag2_200k', 'esc_200k', 'lag2_4m', 'esc_4m', 'lag2_16m', 'esc_16m']):
            checks += 1
            if int(c[f]) != v[j]: mism += 1
    # fresh census rows
    specs = list(csv.DictReader(open(os.path.join(HERE, 'specs2176.tsv'))))
    assert len(specs) == 800
    assert collections.Counter(int(r['J']) for r in specs) == {J: 100 for J in JS}
    assert sorted(set(int(r['table']) for r in specs)) == list(range(1440, 2240))
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, 'rows2176_repl.lzma.b85'), 'rb').read()))
    magic, nr = struct.unpack_from('<8sQ', raw, 0); assert magic == b'T2176M01' and nr == 2400
    fresh = []
    for i in range(2400):
        l16, det = struct.unpack_from('<IB', raw, 16 + i * 5)
        sp = specs[i // 3]; J = int(sp['J']); prod = J * l16
        fresh.append({'J': J, 'salt': SALTS[i % 3], 'prod': prod, 'det': det, 'cls': cls_of(prod)})
    byJ = {str(J): stats([x for x in fresh if x['J'] == J]) for J in JS}
    strata = {f"{J}_{s}": stats([x for x in fresh if x['J'] == J and x['salt'] == s])
              for J in JS for s in SALTS}
    pool = stats(fresh)
    def spread(J):
        vals = {s: strata[f"{J}_{s}"]['deep_min'] for s in SALTS if strata[f"{J}_{s}"]['deep'] > 0}
        return vals, (round(max(vals.values()) / min(vals.values()), 3) if len(vals) > 1 else None)
    v64, sp64 = spread(64); v128, sp128 = spread(128)
    mean_frac = round(sum(byJ[str(J)]['deep_frac'] for J in (40, 48, 56)) / 3, 4)
    A1 = mean_frac >= 0.10
    A2 = all(byJ[str(J)]['deep_frac'] <= 0.02 for J in (96, 128, 192))
    A3 = all(40_000_000 <= byJ[str(J)]['deep_min'] <= 200_000_000 for J in (40, 48, 56))
    B = (sp64 or 0) >= 1.5 or (sp128 or 0) >= 1.5
    C1 = pool['conf_ge6'][1] == 0; C2 = (pool['prec_ge6'] or 0) >= 0.80; C3 = pool['in_gap'] == 0
    refute = []
    if mean_frac < 0.05 or mean_frac > 0.30: refute.append('R1')
    if any(byJ[str(J)]['deep_frac'] > 0.08 for J in (128, 192)): refute.append('R2')
    if (sp64 or 0) < 1.2 and (sp128 or 0) < 1.2: refute.append('R3')
    if not C1 or (pool['prec_ge6'] or 0) < 0.60: refute.append('R4')
    if pool['in_gap'] > 0: refute.append('R5')
    verdict = 'supports' if (A1 and A2 and A3 and B and C1 and C2 and C3) else \
              ('refutes' if refute else 'inconclusive')
    # data-only synthesis from prior shipped packs (credited in report)
    d = []
    dp = lzma.decompress(base64.b85decode(b''.join(
        open(os.path.join(HERE, 'data_pack_2147.b64'), 'rb').read().split())))
    assert dp[:8] == b'T2147D1\0'
    o = 8 + 118 * 36; N = 500
    cur = list(dp[o:o + N]); o += N
    Jm = [32, 64, 128, 256, 512]; Js = [Jm[x] for x in dp[o:o + N]]; o += N; o += 2 * N
    for salt in ['start0', 'salt213', 'salt214']:
        for i in range(N):
            l2 = int.from_bytes(dp[o:o + 3], 'little'); o += 3; det = dp[o]; o += 1
            prod = Js[i] * l2
            d.append({'cohort': 'T-2147', 'J': Js[i], 'prod': prod, 'det': det, 'cls': cls_of(prod)})
    assert o == len(dp)
    sp9 = list(csv.DictReader(open(os.path.join(HERE, 'specs2159.tsv'))))
    r9 = lzma.decompress(base64.b85decode(open(os.path.join(HERE, 'rows2159.lzma.b85'), 'rb').read()))
    magic, n9 = struct.unpack_from('<8sQ', r9, 0); assert magic == b'T2159B01' and n9 == 900
    for i in range(900):
        l4, l8, l16, detp, dets = struct.unpack_from('<IIIBI', r9, 16 + i * 17)
        J = int(sp9[i // 3]['J']); prod = J * l16
        d.append({'cohort': 'T-2159', 'J': J, 'prod': prod, 'det': detp, 'cls': cls_of(prod)})
    sp4 = list(csv.DictReader(open(os.path.join(HERE, 'specs2164.tsv'))))
    r4 = lzma.decompress(base64.b85decode(open(os.path.join(HERE, 'rows2164.lzma.b85'), 'rb').read()))
    magic, n4 = struct.unpack_from('<8sQ', r4, 0); assert magic == b'T2164D01' and n4 == 1500
    for i in range(1500):
        l16, det = struct.unpack_from('<IB', r4, 16 + i * 5)
        J = int(sp4[i // 3]['J']); prod = J * l16
        d.append({'cohort': 'T-2164', 'J': J, 'prod': prod, 'det': det, 'cls': cls_of(prod)})
    assert len(d) == 3900
    d_byJ = {str(J): stats([x for x in d if x['J'] == J]) for J in sorted(set(x['J'] for x in d))}
    d_j32 = {c: stats([x for x in d if x['cohort'] == c and x['J'] == 32])
             for c in ['T-2147', 'T-2159', 'T-2164']}
    d_high = stats([x for x in d if x['J'] >= 32])
    out = {'ok': True, 'task': 'T-2176', 'verdict': verdict,
           'checkpoint_checks': checks, 'checkpoint_mismatches': mism,
           'rows': len(fresh), 'data_rows': len(d),
           'A': {'mean_frac_40_56': mean_frac, 'A1': A1, 'A2': A2, 'A3': A3,
                 'dm_40_56': {str(J): byJ[str(J)]['deep_min'] for J in (40, 48, 56)}},
           'B': {'spread64': sp64, 'spread64_vals': v64, 'spread128': sp128,
                 'spread128_vals': v128, 'B': B},
           'C': {'C1_recall100': C1, 'C2_prec_ge80': C2, 'C3_zero_gap': C3, 'C': C1 and C2 and C3},
           'refute_reasons': refute,
           'fresh_pool_conf_ge6': pool['conf_ge6'], 'fresh_pool_prec_ge6': pool['prec_ge6'],
           'fresh_byJ_deep': {str(J): [byJ[str(J)]['deep'], byJ[str(J)]['deep_frac'],
                                       byJ[str(J)]['deep_min'], byJ[str(J)]['nondeep_max'],
                                       byJ[str(J)]['in_gap']] for J in JS},
           'fits_fresh': fits({J: byJ[str(J)]['deep_min'] for J in JS}),
           'fits_data': fits({int(J): d_byJ[J]['deep_min'] for J in d_byJ}),
           'data_J32_cohorts': {c: [s['deep'], s['deep_frac'], s['prec_ge6']]
                                for c, s in d_j32.items()},
           'data_pool_ge32_conf_ge6': d_high['conf_ge6'],
           'data_pool_ge32_prec_ge6': d_high['prec_ge6']}
    print(json.dumps(out, separators=(',', ':'), sort_keys=True))

if __name__ == '__main__':
    main()
