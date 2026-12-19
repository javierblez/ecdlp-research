#!/usr/bin/env python3
"""T-2224 verifier/analysis (stdlib only, fresh code, no peer code executed).
Reads rows2224.lzma.b85 (six G6 packs decoded as data), recomputes classes,
detP>=6 confusion, per-P l16 distributions, oracle and leave-one-pack-out
P-stratified thresholds, fixed 4e6 comparison, bootstrap CIs, calibration and verdict."""
import base64, collections, json, lzma, math, os, random, struct, sys
B = 4000; SEED = 22242026; CLEAN = 3_200_000; DEEP = 32_000_000; FIXED = 4_000_000
PB = (6, 7, 8)

def pct(v, q):
    v = sorted(v); n = len(v); x = (n - 1) * q
    lo = int(math.floor(x)); hi = int(math.ceil(x))
    return v[lo] if lo == hi else v[lo] + (v[hi] - v[lo]) * (x - lo)

def pctl(v, q): return pct(v, q)

def quant(v):
    if not v: return None
    return dict(n=len(v), min=min(v), q05=round(pctl(v, .05)), q25=round(pctl(v, .25)), median=round(pctl(v, .5)),
                q75=round(pctl(v, .75)), q95=round(pctl(v, .95)), max=max(v))

def pbucket(det):
    return 6 if det == 6 else (7 if det == 7 else 8)

def metrics(rows, pred):
    tp = fp = fn = tn = 0; bs = 0.0; ll = 0.0
    for r, f in zip(rows, pred):
        y = 1 if r['deep'] else 0
        if f:
            if y: tp += 1
            else: fp += 1
            p = 0.999
        else:
            if y: fn += 1
            else: tn += 1
            p = 0.001
        bs += (p - y) ** 2
        ll += -(y * math.log(p) + (1 - y) * math.log(1 - p))
    n = len(rows); deep = tp + fn; nd = fp + tn
    return dict(n=n, deep=deep, nondeep=nd, tp=tp, fp=fp, fn=fn, tn=tn,
                recall=round(tp / deep, 6) if deep else None,
                precision=round(tp / (tp + fp), 6) if tp + fp else None,
                fp_rate=round(fp / nd, 6) if nd else None,
                brier=round(bs / n, 8), logloss=round(ll / n, 8),
                brier_sum=bs, ll_sum=ll)

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    raw = open(os.path.join(here, 'rows2224.lzma.b85'), 'r', encoding='ascii').read()
    header, rest = raw.split('\n', 1); assert header.startswith('#META ')
    META = json.loads(header[6:]); buf = lzma.decompress(base64.b85decode(''.join(rest.split())))
    assert len(buf) == 8700 * 10
    pack_names = [p['name'] for p in META['packs']]
    rows = []; pos = 0
    for _ in range(8700):
        pi, J, curve, salt, l16, det = struct.unpack_from('<BHBBIB', buf, pos); pos += 10
        prod = J * l16; deep = prod > DEEP
        cls = 'deep' if deep else ('clean' if prod <= CLEAN else 'mild')
        rows.append(dict(pack=pi, pack_name=pack_names[pi], J=J, curve=curve, salt=salt, l16=l16, det=det,
                         prod=prod, cls=cls, deep=deep))
    assert pos == len(buf) and len(rows) == META['n_rows'] == 8700
    # per pack/J confusion for detP>=6
    per_pack = {}; per_pack_J = {}
    for pi in range(6):
        rs = [r for r in rows if r['pack'] == pi]
        c = collections.Counter(r['cls'] for r in rs)
        m = metrics(rs, [r['det'] >= 6 for r in rs])
        per_pack[pack_names[pi]] = dict(n=len(rs), clean=c.get('clean', 0), mild=c.get('mild', 0), deep=c.get('deep', 0),
                                        det6_tp=m['tp'], det6_fp=m['fp'], det6_fn=m['fn'], det6_tn=m['tn'])
        for J in sorted(set(r['J'] for r in rs)):
            rj = [r for r in rs if r['J'] == J]; cj = collections.Counter(r['cls'] for r in rj)
            mj = metrics(rj, [r['det'] >= 6 for r in rj])
            per_pack_J['%s_J%d' % (pack_names[pi], J)] = dict(n=len(rj), clean=cj.get('clean', 0), mild=cj.get('mild', 0),
                                                              deep=cj.get('deep', 0), tp=mj['tp'], fp=mj['fp'], fn=mj['fn'], tn=mj['tn'])
    # P buckets among detP>=6 rows
    cand = [r for r in rows if r['det'] >= 6]
    perP = {}
    for P in PB:
        rs = [r for r in cand if pbucket(r['det']) == P]
        d = [r['l16'] for r in rs if r['deep']]; nd = [r['l16'] for r in rs if not r['deep']]
        perP[P] = dict(deep=quant(d), nondeep=quant(nd), support_ok=(len(d) >= 10 and len(nd) >= 10),
                       max_nondeep=(max(nd) if nd else None))
    # pack/J/P support counts (mark insufficient if either class <10)
    support = {}; insuff = 0; total_strata = 0
    for pi in range(6):
        for J in sorted(set(r['J'] for r in rows if r['pack'] == pi)):
            for P in PB:
                rs = [r for r in cand if r['pack'] == pi and r['J'] == J and pbucket(r['det']) == P]
                dd = sum(1 for r in rs if r['deep']); nn = len(rs) - dd
                if rs:
                    total_strata += 1
                    bad = dd < 10 or nn < 10
                    if bad: insuff += 1
                    support['%s_J%d_P%d' % (pack_names[pi], J, P)] = dict(deep=dd, nondeep=nn, insufficient=bad)
    # oracle thresholds per P
    Toracle = {}
    for P in PB:
        mx = perP[P]['max_nondeep']; Toracle[P] = (mx + 1) if mx is not None else FIXED
    def flag_fixed(r): return r['det'] >= 6 and r['l16'] >= FIXED
    def flag_oracle(r): return r['det'] >= 6 and r['l16'] >= Toracle[pbucket(r['det'])]
    pred_fixed = [flag_fixed(r) for r in rows]
    pred_oracle = [flag_oracle(r) for r in rows]
    # LOPO thresholds and predictions
    Tlopo = {}; lopo_info = {}; pred_lopo = [False] * len(rows)
    for pi in range(6):
        T = {}
        for P in PB:
            nd = [r['l16'] for r in rows if r['pack'] != pi and r['det'] >= 6 and not r['deep'] and pbucket(r['det']) == P]
            T[P] = (max(nd) + 1) if nd else FIXED
            lopo_info['%s_P%d' % (pack_names[pi], P)] = dict(train_nondeep=len(nd), threshold=T[P])
        Tlopo[pack_names[pi]] = T
        for i, r in enumerate(rows):
            if r['pack'] == pi and r['det'] >= 6 and r['l16'] >= T[pbucket(r['det'])]:
                pred_lopo[i] = True
    met_fixed = metrics(rows, pred_fixed); met_oracle = metrics(rows, pred_oracle); met_lopo = metrics(rows, pred_lopo)
    # per-pack metrics
    fold = {}
    for pi in range(6):
        idx = [i for i, r in enumerate(rows) if r['pack'] == pi]
        rs = [rows[i] for i in idx]
        pf = [pred_fixed[i] for i in idx]; po = [pred_oracle[i] for i in idx]; pl = [pred_lopo[i] for i in idx]
        mf = metrics(rs, pf); mo = metrics(rs, po); ml = metrics(rs, pl)
        fold[pack_names[pi]] = dict(rows=len(rs), deep_rows=mf['deep'], recall_fixed=mf['recall'], recall_oracle=mo['recall'],
                                    recall_lopo=ml['recall'], fp_fixed=mf['fp'], fp_oracle=mo['fp'], fp_lopo=ml['fp'],
                                    gain_oracle_pp=round((mo['recall'] - mf['recall']) * 100, 4),
                                    gain_lopo_pp=round((ml['recall'] - mf['recall']) * 100, 4),
                                    brier_fixed=mf['brier'], brier_lopo=ml['brier'], ll_fixed=mf['logloss'], ll_lopo=ml['logloss'])
    # bootstrap over packs (clusters)
    rng = random.Random(SEED); picks = [[rng.randrange(6) for _ in range(6)] for _ in range(B)]
    pk = {}
    for pi in range(6):
        idx = [i for i, r in enumerate(rows) if r['pack'] == pi]; rs = [rows[i] for i in idx]
        pk[pi] = dict(n=len(rs), deep=sum(r['deep'] for r in rs),
                      tp_f=sum(1 for i in idx if r_deep(rows[i]) and pred_fixed[i]),
                      tp_o=sum(1 for i in idx if r_deep(rows[i]) and pred_oracle[i]),
                      tp_l=sum(1 for i in idx if r_deep(rows[i]) and pred_lopo[i]),
                      bs_f=metrics(rs, [pred_fixed[i] for i in idx])['brier_sum'], ll_f=metrics(rs, [pred_fixed[i] for i in idx])['ll_sum'],
                      bs_o=metrics(rs, [pred_oracle[i] for i in idx])['brier_sum'], ll_o=metrics(rs, [pred_oracle[i] for i in idx])['ll_sum'],
                      bs_l=metrics(rs, [pred_lopo[i] for i in idx])['brier_sum'], ll_l=metrics(rs, [pred_lopo[i] for i in idx])['ll_sum'])
    bo_or = []; bo_lp = []; bd_bs_or = []; bd_bs_lp = []; bd_ll_or = []; bd_ll_lp = []
    for pick in picks:
        n = sum(pk[p]['n'] for p in pick); deep = sum(pk[p]['deep'] for p in pick)
        tp_f = sum(pk[p]['tp_f'] for p in pick); tp_o = sum(pk[p]['tp_o'] for p in pick); tp_l = sum(pk[p]['tp_l'] for p in pick)
        bo_or.append((tp_o - tp_f) / deep * 100.0); bo_lp.append((tp_l - tp_f) / deep * 100.0)
        bsf = sum(pk[p]['bs_f'] for p in pick) / n; bso = sum(pk[p]['bs_o'] for p in pick) / n; bsl = sum(pk[p]['bs_l'] for p in pick) / n
        llf = sum(pk[p]['ll_f'] for p in pick) / n; llo = sum(pk[p]['ll_o'] for p in pick) / n; lll = sum(pk[p]['ll_l'] for p in pick) / n
        bd_bs_or.append(bso - bsf); bd_bs_lp.append(bsl - bsf); bd_ll_or.append(llo - llf); bd_ll_lp.append(lll - llf)
    gain_or = (met_oracle['tp'] - met_fixed['tp']) / met_fixed['deep'] * 100.0
    gain_lp = (met_lopo['tp'] - met_fixed['tp']) / met_fixed['deep'] * 100.0
    ci_or = [round(pct(bo_or, .025), 4), round(pct(bo_or, .975), 4)]
    ci_lp = [round(pct(bo_lp, .025), 4), round(pct(bo_lp, .975), 4)]
    fold_lp = [fold[k]['gain_lopo_pp'] for k in fold]; fold_or = [fold[k]['gain_oracle_pp'] for k in fold]
    if (gain_or >= 3.0 and ci_or[0] > 0) or (gain_lp >= 3.0 and ci_lp[0] > 0):
        verdict = 'supports_p_stratified_advantage'
    elif gain_or < 1.0 and gain_lp < 1.0 and ((max(fold_lp) < 1.0) or (min(fold_lp) < 0 < max(fold_lp))) \
            and ci_or[0] <= 0 <= ci_or[1] and ci_lp[0] <= 0 <= ci_lp[1]:
        verdict = 'supports_4e6_p_invariance'
    else:
        verdict = 'inconclusive'
    # calibration curves: magnitude bins over detP>=6 rows
    bins = [(0, 2_000_000), (2_000_000, 2_500_000), (2_500_000, 3_000_000), (3_000_000, 3_500_000),
            (3_500_000, 4_000_000), (4_000_000, 1 << 62)]
    cand_idx = [i for i, r in enumerate(rows) if r['det'] >= 6]
    cal = []
    for lo, hi in bins:
        ii = [i for i in cand_idx if lo <= rows[i]['l16'] < hi]
        n = len(ii)
        if not n: cal.append(dict(bin=[lo, hi], n=0)); continue
        deepn = sum(1 for i in ii if rows[i]['deep'])
        cal.append(dict(bin=[lo, hi], n=n, deep=deepn, deep_frac=round(deepn / n, 4),
                        fixed_pos=round(sum(1 for i in ii if pred_fixed[i]) / n, 4),
                        oracle_pos=round(sum(1 for i in ii if pred_oracle[i]) / n, 4),
                        lopo_pos=round(sum(1 for i in ii if pred_lopo[i]) / n, 4)))
    final = dict(task='T-2224', verdict=verdict, rows=len(rows), packs=6, deep=met_fixed['deep'], nondeep=met_fixed['nondeep'],
                 det6_tp=met_fixed['tp'], det6_fp=met_fixed['fp'], det6_fn=met_fixed['fn'], det6_tn=met_fixed['tn'],
                 fixed_recall=met_fixed['recall'], oracle_gain_pp=round(gain_or, 4), oracle_gain_ci=ci_or,
                 lopo_gain_pp=round(gain_lp, 4), lopo_gain_ci=ci_lp,
                 fixed_fp=met_fixed['fp'], oracle_fp=met_oracle['fp'], lopo_fp=met_lopo['fp'],
                 fixed_brier=met_fixed['brier'], oracle_brier=met_oracle['brier'], lopo_brier=met_lopo['brier'],
                 fixed_logloss=met_fixed['logloss'], oracle_logloss=met_oracle['logloss'], lopo_logloss=met_lopo['logloss'],
                 brier_diff_oracle=round(met_oracle['brier'] - met_fixed['brier'], 8),
                 brier_diff_lopo=round(met_lopo['brier'] - met_fixed['brier'], 8),
                 brier_diff_lopo_ci=[round(pct(bd_bs_lp, .025), 8), round(pct(bd_bs_lp, .975), 8)],
                 logloss_diff_oracle=round(met_oracle['logloss'] - met_fixed['logloss'], 8),
                 logloss_diff_lopo=round(met_lopo['logloss'] - met_fixed['logloss'], 8),
                 logloss_diff_lopo_ci=[round(pct(bd_ll_lp, .025), 8), round(pct(bd_ll_lp, .975), 8)],
                 fold_gain_lopo_pp=fold_lp, fold_gain_oracle_pp=fold_or,
                 insufficient_pack_J_P_strata=insuff, pack_J_P_strata=total_strata)
    full = dict(final=final, per_pack=per_pack, per_pack_J=per_pack_J, per_P={str(k): v for k, v in perP.items()},
                oracle_thresholds={str(k): v for k, v in Toracle.items()}, lopo_thresholds=lopo_info,
                metrics=dict(fixed={k: v for k, v in met_fixed.items() if not k.endswith('_sum')},
                             oracle={k: v for k, v in met_oracle.items() if not k.endswith('_sum')},
                             lopo={k: v for k, v in met_lopo.items() if not k.endswith('_sum')}),
                fold=fold, calibration=cal, support=support)
    sys.stdout.write(json.dumps(full, ensure_ascii=True, separators=(',', ':')) + '\n')
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(final, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000, len(last)
    sys.stdout.write(last + '\n')

def r_deep(r): return r['deep']

if __name__ == '__main__':
    main()
