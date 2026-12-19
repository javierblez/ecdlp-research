#!/usr/bin/env python3
"""T-2052 stdlib verifier/analysis: bit-size test of end-game exponent and cap-memory tradeoff.

Reads curves2052.json, configs2052.json and rows2052.lzma.b85 (17-byte packed solve records).
Independently certifies 15 curves (5 each at 24/32/36 bits), rebuilds all targets and checks
[k]P=Q for every one of 26400 rows, then recomputes per-cell axes, cap1-vs-cap4 paired deltas,
the end-game exponent gamma/alpha with curve-cluster bootstrap CIs, and cross-bit-size alpha
differences. Stdlib only; no peer code executed.
"""
import base64, json, lzma, math, os, random, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
BITS = (24, 32, 36)
NCURV = 5; NREP = 80; CELLS = 66; NROWS = 26400; BOOT = 2000


def find_file(name):
    for base in (HERE, os.getcwd()):
        p = os.path.join(base, name)
        if os.path.exists(p):
            return p
    raise FileNotFoundError(name)


def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) % p * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p, a):
    R = None; B = P
    while k:
        if k & 1: R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a); k >>= 1
    return R


def pct(v, q):
    n = len(v); pos = (n - 1) * q
    lo = int(math.floor(pos)); hi = int(math.ceil(pos))
    return v[lo] if lo == hi else v[lo] + (v[hi] - v[lo]) * (pos - lo)


def certify(curves):
    qmap = {}
    seen = {}
    for c in curves:
        b, ci = c['bits'], c['id']
        assert b in BITS
        seen[(b, ci)] = len(c['targets'])
        p, a, bb, r = c['p'], c['a'], c['b'], c['r']
        P = tuple(c['P'])
        assert p.bit_length() == b and is_prime(p) and is_prime(r)
        assert (4 * a * a * a + 27 * bb * bb) % p != 0
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + bb)) % p == 0 and P != (0, 0)
        assert ec_mul(r, P, p, a) is None
        upper = p + 1 + 2 * math.isqrt(p) + 2; lower = p + 1 - 2 * math.isqrt(p) - 2
        assert lower <= r <= upper and 2 * r > upper
        assert len(c['targets']) == NREP
        for rep, kt in enumerate(c['targets']):
            assert 0 < kt < r
            qmap[(b, ci, rep)] = ec_mul(kt, P, p, a)
    for b in BITS:
        for ci in range(NCURV):
            assert seen.get((b, ci)) == NREP
    return qmap


def main():
    t0 = time.time()
    cdoc = json.load(open(find_file('curves2052.json'), encoding='utf-8'))
    cfgdoc = json.load(open(find_file('configs2052.json'), encoding='utf-8'))
    curves = cdoc['curves']; cells = sorted(cfgdoc['cells'], key=lambda c: c['cell'])
    assert len(curves) == 15 and len(cells) == CELLS
    qmap = certify(curves)
    cby = {(c['bits'], c['id']): c for c in curves}
    raw = lzma.decompress(base64.b85decode(open(find_file('rows2052.lzma.b85'), 'rb').read()))
    assert len(raw) == NROWS * 17
    rows = []; bad_scalar = 0; bad_flag = 0; seen = set()
    cfg = {c['cell']: c for c in cells}
    for i in range(NROWS):
        off = i * 17
        b, cell, curve, rep, flags = raw[off], raw[off+1], raw[off+2], raw[off+3], raw[off+4]
        k = int.from_bytes(raw[off+5:off+10], 'little')
        adds = int.from_bytes(raw[off+10:off+13], 'little')
        ent = int.from_bytes(raw[off+13:off+15], 'little')
        cap = int.from_bytes(raw[off+15:off+17], 'little')
        degen = 1 if (flags & 4) else 0
        seen.add((cell, curve, rep))
        c = cby.get((b, curve)); cf = cfg.get(cell)
        if c is None or cf is None or cf['bits'] != b:
            bad_flag += 1; continue
        if (flags & 3) != 3:
            bad_flag += 1
        P = tuple(c['P'])
        if not (0 < k < c['r']) or ec_mul(k, P, c['p'], c['a']) != qmap[(b, curve, rep)]:
            bad_scalar += 1
        w = cf['w']
        if adds < 20 or ent < 1 or cap < 0 or cap > 65535:
            bad_flag += 1
        rounds = (adds + w - 1) // w  # lockstep invariant verified on engine rows
        rows.append((b, cell, curve, rep, k, adds, rounds, ent, cap, degen))
    coverage_ok = len(seen) == NROWS and all((c, ci, rp) in seen for c in range(CELLS) for ci in range(NCURV) for rp in range(NREP))
    verified = bad_scalar == 0 and bad_flag == 0 and coverage_ok

    # aggregate per cell and curve
    mc = {}
    for key in [(c['cell'], ci) for c in cells for ci in range(NCURV)]:
        mc[key] = []
    for r in rows:
        mc[(r[1], r[2])].append(r)
    r_by_case = {(c['bits'], c['id']): c['r'] for c in curves}
    cell_mean = {}
    for cf in cells:
        cid = cf['cell']; w = cf['w']; b = cf['bits']
        for ci in range(NCURV):
            rr = mc[(cid, ci)]
            assert len(rr) == NREP
            lead = math.sqrt(math.pi * r_by_case[(b, ci)] / 2.0) / w
            # store curve means: mem, adds, rounds, D, capped, peak
            cell_mean.setdefault(cid, []).append([
                sum(x[7] for x in rr) / len(rr),
                sum(x[5] for x in rr) / len(rr),
                sum(x[6] for x in rr) / len(rr),
                sum(x[6] - lead for x in rr) / len(rr),
                sum(x[8] for x in rr) / len(rr),
                max(x[7] for x in rr),
            ])
    # bootstrap indices over curves
    rng = random.Random(20261219)
    bidx = [[rng.randrange(NCURV) for _ in range(NCURV)] for _ in range(BOOT)]

    def cell_agg(cid, idx=None):
        cm = cell_mean[cid]
        if idx is None:
            idx = range(NCURV)
        n = len(idx)
        return [sum(cm[j][m] for j in idx) / n for m in range(5)] + [max(cm[j][5] for j in idx)]

    stats = {}
    for cf in cells:
        cid = cf['cell']
        a = cell_agg(cid)
        bm, bw, br, bd, bc, bp = [], [], [], [], [], []
        for idx in bidx:
            x = cell_agg(cid, idx)
            bm.append(x[0]); bw.append(x[1]); br.append(x[2]); bd.append(x[3]); bc.append(x[4]); bp.append(x[5])
        for arr in (bm, bw, br, bd, bc, bp): arr.sort()
        stats[cid] = {
            'bits': cf['bits'], 'db': cf['db'], 'J': cf['J'], 'w': cf['w'], 'capmult': cf['capmult'], 'cap': cf['cap'],
            'mem': a[0], 'mem_ci': [pct(bm, .025), pct(bm, .975)],
            'work': a[1], 'work_ci': [pct(bw, .025), pct(bw, .975)],
            'elapsed': a[2], 'elapsed_ci': [pct(br, .025), pct(br, .975)],
            'D': a[3], 'D_ci': [pct(bd, .025), pct(bd, .975)],
            'capped': a[4], 'capped_ci': [pct(bc, .025), pct(bc, .975)],
            'peak': a[5], 'peak_ci': [pct(bp, .025), pct(bp, .975)],
        }

    # End-game exponent fit: core J=64 capmult=4 cells, D = b(w)*2^DB, log b vs log w.
    core_by_bw = {}
    for cf in cells:
        if cf['J'] == 64 and cf['capmult'] == 4:
            core_by_bw[(cf['bits'], cf['w'], cf['db'])] = cf['cell']

    def fit_bits(Dvals):
        out = {}
        for b in BITS:
            bs = {}
            for w in (1, 4, 16, 64):
                xs = [float(1 << db) for db in (6, 8, 10, 12)]
                ys = [Dvals[core_by_bw[(b, w, db)]] for db in (6, 8, 10, 12)]
                bs[w] = sum(x * y for x, y in zip(xs, ys)) / sum(x * x for x in xs)
            lws = [math.log(w) for w in (1, 4, 16, 64)]
            lbs = [math.log(bs[w]) for w in (1, 4, 16, 64)]
            mw = sum(lws) / 4.0; mb = sum(lbs) / 4.0
            gamma = sum((x - mw) * (y - mb) for x, y in zip(lws, lbs)) / sum((x - mw) ** 2 for x in lws)
            out[b] = {'b': bs, 'gamma': gamma, 'alpha': 1.0 + gamma}
        return out

    D_point = {cid: cell_mean[cid][0][3] for cid in cell_mean}
    # cell_mean list entries are per curve; mean D is average
    D_point = {cid: sum(x[3] for x in cell_mean[cid]) / NCURV for cid in cell_mean}
    fit_point = fit_bits(D_point)
    boots = {b: {'gamma': [], 'alpha': []} for b in BITS}
    diffs = {(32, 24): [], (36, 24): [], (36, 32): []}
    D_rep = {}
    for idx in bidx:
        vals = {cid: sum(cell_mean[cid][j][3] for j in idx) / len(idx) for cid in cell_mean}
        fp = fit_bits(vals)
        for b in BITS:
            boots[b]['gamma'].append(fp[b]['gamma']); boots[b]['alpha'].append(fp[b]['alpha'])
        for key, (b1, b0) in { (32, 24): (32, 24), (36, 24): (36, 24), (36, 32): (36, 32) }.items():
            diffs[key].append(fp[b1]['alpha'] - fp[b0]['alpha'])
    for b in BITS:
        boots[b]['gamma'].sort(); boots[b]['alpha'].sort()
    for key in diffs: diffs[key].sort()

    # Cap paired differences capmult=1 minus capmult=4, same bits/DB/w.
    cap_pairs = []
    for b in BITS:
        for db in (6, 8):
            for w in (1, 4, 16):
                c4 = core_by_bw[(b, w, db)]
                c1 = next(c['cell'] for c in cells if c['bits'] == b and c['db'] == db and c['w'] == w and c['capmult'] == 1)
                deltas = {k: [] for k in ('mem', 'work', 'elapsed', 'capped')}
                for m in range(5):
                    d = cell_mean[c1][m]; e = cell_mean[c4][m]
                    # indices: 0 mem,1 work,2 rounds,3 D,4 capped
                    deltas['mem'].append(d[0] - e[0]); deltas['work'].append(d[1] - e[1])
                    deltas['elapsed'].append(d[2] - e[2]); deltas['capped'].append(d[4] - e[4])
                out = {}
                for key in deltas:
                    arr = deltas[key]; boot = []
                    for idx in bidx:
                        boot.append(sum(arr[j] for j in idx) / len(idx))
                    boot.sort()
                    out[key] = [sum(arr) / NCURV, pct(boot, .025), pct(boot, .975)]
                cap_pairs.append({'bits': b, 'db': db, 'w': w, 'cap1_cell': c1, 'cap4_cell': c4, **out})

    # print human summary
    print('T-2052 verifier: curves=15 rows=%d scalar_bad=%d flag_bad=%d coverage_ok=%s' % (NROWS, bad_scalar, bad_flag, coverage_ok))
    print('ENDGAME D ~ b(w)*2^DB (J=64, capmult=4), gamma=alpha-1:')
    for b in BITS:
        fp = fit_point[b]
        print(' bits %d: b=[%.4f, %.4f, %.4f, %.4f] gamma=%.4f alpha=%.4f gamma_CI=[%.4f,%.4f] alpha_CI=[%.4f,%.4f]' % (
            b, fp['b'][1], fp['b'][4], fp['b'][16], fp['b'][64], fp['gamma'], fp['alpha'],
            pct(boots[b]['gamma'], .025), pct(boots[b]['gamma'], .975),
            pct(boots[b]['alpha'], .025), pct(boots[b]['alpha'], .975)))
    print('ALPHA DIFFS: 32-24 %.4f [%.4f,%.4f]; 36-24 %.4f [%.4f,%.4f]; 36-32 %.4f [%.4f,%.4f]' % (
        fit_point[32]['alpha'] - fit_point[24]['alpha'], pct(diffs[(32,24)], .025), pct(diffs[(32,24)], .975),
        fit_point[36]['alpha'] - fit_point[24]['alpha'], pct(diffs[(36,24)], .025), pct(diffs[(36,24)], .975),
        fit_point[36]['alpha'] - fit_point[32]['alpha'], pct(diffs[(36,32)], .025), pct(diffs[(36,32)], .975)))
    print('CAP PAIRS cap1-cap4: bits db w dMem [CI] dWork [CI] dElapsed [CI] dCapped')
    for p in cap_pairs:
        print(' %2d %d %2d dMem %8.1f [%8.1f,%8.1f] dWork %8.1f [%8.1f,%8.1f] dEl %7.2f [%7.2f,%7.2f] dCap %7.1f' % (
            p['bits'], p['db'], p['w'], p['mem'][0], p['mem'][1], p['mem'][2],
            p['work'][0], p['work'][1], p['work'][2], p['elapsed'][0], p['elapsed'][1], p['elapsed'][2], p['capped'][0]))
    print('CELLS bits cell db w capm mem peak work elapsed D capped')
    for cid in range(CELLS):
        s = stats[cid]
        print('%2d %2d %2d %2d %d %5d %8.1f %7d %10.1f %10.1f %8.1f %7.1f' % (
            s['bits'], cid, s['db'], s['w'], s['capmult'], s['cap'], s['mem'], s['peak'], s['work'], s['elapsed'], s['D'], s['capped']))

    cap_pos = sum(1 for p in cap_pairs if p['mem'][0] > 0)
    cap_ci_pos = sum(1 for p in cap_pairs if p['mem'][1] > 0)
    gamma_excl = {str(b): (pct(boots[b]['gamma'], .975) < -1.0 or pct(boots[b]['gamma'], .025) > -1.0) for b in BITS}
    final = {
        'ok': bool(verified), 'rows': NROWS, 'curves_certified': 15, 'cells': CELLS,
        'scalar_verified': NROWS - bad_scalar, 'scalar_bad': bad_scalar, 'flag_bad': bad_flag,
        'coverage_ok': bool(coverage_ok),
        'alpha': {str(b): round(fit_point[b]['alpha'], 4) for b in BITS},
        'gamma': {str(b): round(fit_point[b]['gamma'], 4) for b in BITS},
        'gamma_ci': {str(b): [round(pct(boots[b]['gamma'], .025), 4), round(pct(boots[b]['gamma'], .975), 4)] for b in BITS},
        'alpha_ci': {str(b): [round(pct(boots[b]['alpha'], .025), 4), round(pct(boots[b]['alpha'], .975), 4)] for b in BITS},
        'b_w': {str(b): {str(w): round(fit_point[b]['b'][w], 4) for w in (1, 4, 16, 64)} for b in BITS},
        'alpha_diff': {
            '32_24': [round(fit_point[32]['alpha'] - fit_point[24]['alpha'], 4), round(pct(diffs[(32,24)], .025), 4), round(pct(diffs[(32,24)], .975), 4)],
            '36_24': [round(fit_point[36]['alpha'] - fit_point[24]['alpha'], 4), round(pct(diffs[(36,24)], .025), 4), round(pct(diffs[(36,24)], .975), 4)],
            '36_32': [round(fit_point[36]['alpha'] - fit_point[32]['alpha'], 4), round(pct(diffs[(36,32)], .025), 4), round(pct(diffs[(36,32)], .975), 4)],
        },
        'gamma_minus1_excluded': gamma_excl,
        'cap_pairs_total': len(cap_pairs), 'cap_mem_delta_positive': cap_pos, 'cap_mem_ci_above0': cap_ci_pos,
        'cap_mem_delta_min': round(min(p['mem'][0] for p in cap_pairs), 2),
        'cap_mem_delta_max': round(max(p['mem'][0] for p in cap_pairs), 2),
        'cap_work_ci_above0': sum(1 for p in cap_pairs if p['work'][1] > 0),
        'verifier_seconds': round(time.time() - t0, 2),
    }
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('b_w', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if verified else 1


if __name__ == '__main__':
    sys.exit(main())
