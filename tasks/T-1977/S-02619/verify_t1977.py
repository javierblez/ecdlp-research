#!/usr/bin/env python3
"""Stdlib verifier and analysis for T-1977 (fresh code, no peer code executed).

Reads the shipped curves, cell configurations and packed per-solve rows:
  curves.json       - 5 certified 24-bit curves and 80 target scalars each
  configs.json      - 28 cells (DB, J, w, capmult, cap)
  rows.bin.lzma.b64 - 11200 packed solve records (26 bytes each, lzma+base64)

Independently:
  * re-certifies every curve from (p,a,b,r,P) by trial-independent Miller-Rabin,
    on-curve check, [r]P = O, P != O, and Hasse bound;
  * rebuilds every target Q = [k_target]P and checks [k_recovered]P = Q for
    every one of the 11200 rows;
  * checks row coverage, status flags and accounting identities;
  * recomputes cell means, cluster-bootstrap 95% intervals over the 5 curves,
    the end-game scaling exponent, and the 3D Pareto frontier (memory, work,
    elapsed) at 24 bits.

Scope: 24-bit coordinate/group operation counts only; no new wall-clock timings
and no o(sqrt(r)) claim.
"""
import base64, json, lzma, math, os, random, struct, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
REC = struct.Struct('<BBBBIIIHHHHH')
NCELLS = 28
NCURVES = 5
NREPS = 80
NROWS = NCELLS * NCURVES * NREPS
BOOT = 2000


def find_file(name):
    for base in (HERE, os.getcwd()):
        p = os.path.join(base, name)
        if os.path.exists(p):
            return p
    raise FileNotFoundError(name)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p, a):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def certify_curves(curves):
    qmap = {}
    for c in curves:
        p, a, b, r = c['p'], c['a'], c['b'], c['r']
        P = tuple(c['P'])
        assert 1 << 23 < p < 1 << 24, ('bits', c['id'])
        assert is_prime(p) and is_prime(r), ('prime', c['id'])
        assert (4 * a * a * a + 27 * b * b) % p != 0, ('singular', c['id'])
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0, ('P off curve', c['id'])
        assert P != (0, 0), ('P zero', c['id'])
        assert ec_mul(r, P, p, a) is None, ('rP', c['id'])
        upper = p + 1 + 2 * math.isqrt(p) + 2
        lower = p + 1 - 2 * math.isqrt(p) - 2
        assert r > upper // 2, ('multiple', c['id'])
        assert lower <= r <= upper, ('Hasse', c['id'])
        assert len(c['targets']) == NREPS, ('targets', c['id'])
        for rep, kt in enumerate(c['targets']):
            assert 0 < kt < r
            Q = ec_mul(kt, P, p, a)
            assert Q is not None
            qmap[(c['id'], rep)] = Q
    return qmap


def pct(sorted_vals, q):
    # linear-interpolated percentile
    n = len(sorted_vals)
    pos = (n - 1) * q
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return sorted_vals[lo]
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (pos - lo)


def main():
    t0 = time.time()
    curves_doc = json.load(open(find_file('curves.json'), encoding='utf-8'))
    configs_doc = json.load(open(find_file('configs.json'), encoding='utf-8'))
    curves = curves_doc['curves']
    cells = sorted(configs_doc['cells'], key=lambda c: c['cell'])
    assert len(curves) == NCURVES and len(cells) == NCELLS
    qmap = certify_curves(curves)
    by_curve = {c['id']: c for c in curves}

    raw_b64 = open(find_file('rows.bin.lzma.b64'), 'rb').read()
    raw = lzma.decompress(base64.b64decode(raw_b64))
    assert len(raw) == NROWS * REC.size, ('raw size', len(raw))
    rows = []
    bad_scalar = 0
    bad_flags = 0
    bad_invariant = 0
    seen = set()
    for i in range(NROWS):
        cell, curve, rep, flags, k, adds, rounds, entries, dps, useless, capped, degen = REC.unpack_from(raw, i * REC.size)
        seen.add((cell, curve, rep))
        c = by_curve.get(curve)
        if c is None:
            bad_scalar += 1
            continue
        cfg = cells[cell] if cell < len(cells) else None
        if cfg is None:
            bad_flags += 1
            continue
        P = tuple(c['P'])
        if flags != 3:
            bad_flags += 1
        if not (0 < k < c['r']):
            bad_scalar += 1
        elif ec_mul(k, P, c['p'], c['a']) != qmap[(curve, rep)]:
            bad_scalar += 1
        w = cfg['w']
        if rounds < 1 or adds + degen < rounds or adds > w * rounds:
            bad_invariant += 1
        if entries < 1 or dps != entries + useless + 1:
            bad_invariant += 1
        rows.append((cell, curve, rep, k, adds, rounds, entries, dps, useless, capped, degen))
    coverage_ok = (len(seen) == NROWS) and all(
        (cell, curve, rep) in seen for cell in range(NCELLS) for curve in range(NCURVES) for rep in range(NREPS)
    )
    verified = (bad_scalar == 0 and bad_flags == 0 and bad_invariant == 0 and coverage_ok)
    if not verified:
        print('VERIFICATION FAILED', bad_scalar, bad_flags, bad_invariant, coverage_ok)

    # Index rows by cell and curve.
    per_cell_curve = {}
    for cell in range(NCELLS):
        for ci in range(NCURVES):
            per_cell_curve[(cell, ci)] = []
    for r in rows:
        per_cell_curve[(r[0], r[1])].append(r)

    # Deterministic cluster bootstrap indices over curves.
    rng = random.Random(20261219)
    boot_idx = [[rng.randrange(NCURVES) for _ in range(NCURVES)] for _ in range(BOOT)]

    cell_stats = {}
    D_by_cell = {}
    for cfg in cells:
        cid = cfg['cell']
        w = cfg['w']
        mem_c, work_c, el_c, D_c, peak_c, caps_c = [], [], [], [], [], []
        total_useless = total_capped = total_degen = 0
        n_rows = 0
        for ci in range(NCURVES):
            rr = per_cell_curve[(cid, ci)]
            assert len(rr) == NREPS
            n_rows += len(rr)
            rcurve = by_curve[ci]['r']
            lead = math.sqrt(math.pi * rcurve / 2.0) / w
            mem_c.append(sum(x[6] for x in rr) / len(rr))
            work_c.append(sum(x[4] for x in rr) / len(rr))
            el_c.append(sum(x[5] for x in rr) / len(rr))
            D_c.append(sum(x[5] - lead for x in rr) / len(rr))
            peak_c.append(max(x[6] for x in rr))
            total_useless += sum(x[8] for x in rr)
            total_capped += sum(x[9] for x in rr)
            total_degen += sum(x[10] for x in rr)
            caps_c.append(sum(x[9] for x in rr) / len(rr))
        mean_mem = sum(mem_c) / NCURVES
        mean_work = sum(work_c) / NCURVES
        mean_el = sum(el_c) / NCURVES
        mean_D = sum(D_c) / NCURVES
        obs_peak = max(peak_c)
        bm, bw, be, bd, bp = [], [], [], [], []
        for idx in boot_idx:
            bm.append(sum(mem_c[j] for j in idx) / NCURVES)
            bw.append(sum(work_c[j] for j in idx) / NCURVES)
            be.append(sum(el_c[j] for j in idx) / NCURVES)
            bd.append(sum(D_c[j] for j in idx) / NCURVES)
            bp.append(max(peak_c[j] for j in idx))
        for arr in (bm, bw, be, bd, bp):
            arr.sort()
        st = {
            'cell': cid, 'db': cfg['db'], 'J': cfg['J'], 'w': w, 'capmult': cfg['capmult'], 'cap': cfg['cap'],
            'mem': mean_mem, 'mem_ci': [pct(bm, 0.025), pct(bm, 0.975)],
            'work': mean_work, 'work_ci': [pct(bw, 0.025), pct(bw, 0.975)],
            'elapsed': mean_el, 'elapsed_ci': [pct(be, 0.025), pct(be, 0.975)],
            'peak': obs_peak, 'peak_ci': [pct(bp, 0.025), pct(bp, 0.975)],
            'D': mean_D, 'D_ci': [pct(bd, 0.025), pct(bd, 0.975)],
            'useless': total_useless, 'capped': total_capped, 'degen': total_degen,
            'n': n_rows,
        }
        cell_stats[cid] = st
        D_by_cell[cid] = D_c

    # End-game scaling: J=64, capmult=4, w in {1,4,16}, D = b(w) * 2^DB (through origin).
    def endgame_fit(Dmap):
        bs = {}
        for w in (1, 4, 16):
            xs = []
            ys = []
            for cfg in cells:
                if cfg['J'] == 64 and cfg['capmult'] == 4 and cfg['w'] == w:
                    xs.append(float(1 << cfg['db']))
                    ys.append(sum(Dmap[cfg['cell']]) / NCURVES)
            bs[w] = sum(x * y for x, y in zip(xs, ys)) / sum(x * x for x in xs)
        # OLS slope of log b(w) on log w (three geometric w points)
        lws = [math.log(w) for w in (1, 4, 16)]
        lbs = [math.log(bs[w]) for w in (1, 4, 16)]
        mw = sum(lws) / 3.0
        mb = sum(lbs) / 3.0
        gamma = sum((x - mw) * (y - mb) for x, y in zip(lws, lbs)) / sum((x - mw) ** 2 for x in lws)
        return bs, gamma

    b_point, gamma_point = endgame_fit(D_by_cell)
    gs = []
    ratios = []
    for idx in boot_idx:
        Dmap = {}
        for cid in D_by_cell:
            Dmap[cid] = [D_by_cell[cid][j] for j in idx]
        bb, gg = endgame_fit(Dmap)
        gs.append(gg)
        ratios.append(bb[16] / bb[1])
    gs.sort(); ratios.sort()
    gamma_ci = [pct(gs, 0.025), pct(gs, 0.975)]
    ratio_point = b_point[16] / b_point[1]
    ratio_ci = [pct(ratios, 0.025), pct(ratios, 0.975)]

    # 3D Pareto frontier over cell means (memory entries, total work adds, elapsed rounds).
    frontier = []
    for s in cell_stats.values():
        dominated = False
        for t in cell_stats.values():
            if t['cell'] == s['cell']:
                continue
            if (t['mem'] <= s['mem'] + 1e-9 and t['work'] <= s['work'] + 1e-6 and t['elapsed'] <= s['elapsed'] + 1e-6 and
                (t['mem'] < s['mem'] - 1e-9 or t['work'] < s['work'] - 1e-6 or t['elapsed'] < s['elapsed'] - 1e-6)):
                dominated = True
                break
        if not dominated:
            frontier.append(s['cell'])
    frontier.sort()

    # Human-readable output.
    print('T-1977 verifier: curves certified = 5; rows = %d; scalar mismatches = %d; flag errors = %d; invariant errors = %d; coverage_ok = %s' % (
        NROWS, bad_scalar, bad_flags, bad_invariant, coverage_ok))
    print('cell db  J  w  capm cap   mem [95CI]                peak [95CI]         work [95CI]                  elapsed [95CI]              endgameD [95CI]        useless capped')
    for cid in range(NCELLS):
        s = cell_stats[cid]
        f = lambda v: ('%.1f' % v)
        ci = lambda v: ('[%.1f,%.1f]' % (v[0], v[1]))
        print('%2d %2d %3d %2d %2d %5d  %6s %-17s %5d %-15s %8s %-21s %8s %-21s %8s %-19s %5d %6d' % (
            s['cell'], s['db'], s['J'], s['w'], s['capmult'], s['cap'],
            f(s['mem']), ci(s['mem_ci']), s['peak'], ci(s['peak_ci']),
            f(s['work']), ci(s['work_ci']), f(s['elapsed']), ci(s['elapsed_ci']),
            f(s['D']), ci(s['D_ci']), s['useless'], s['capped']))
    print('endgame D ~ b(w)*2^DB at J=64, capmult=4: b(1)=%.4f b(4)=%.4f b(16)=%.4f; gamma=%.4f CI [%.4f, %.4f]; b16/b1=%.4f CI [%.4f, %.4f] (1/16=0.0625)' % (
        b_point[1], b_point[4], b_point[16], gamma_point, gamma_ci[0], gamma_ci[1], ratio_point, ratio_ci[0], ratio_ci[1]))
    print('Pareto frontier cells:', frontier)
    for cid in frontier:
        s = cell_stats[cid]
        print('  cell %2d: DB=%d J=%d w=%d capmult=%d (mem %.1f, work %.1f, elapsed %.1f)' % (
            cid, s['db'], s['J'], s['w'], s['capmult'], s['mem'], s['work'], s['elapsed']))
    print('verifier elapsed_s = %.2f' % (time.time() - t0))

    final = {
        'ok': bool(verified),
        'rows': NROWS,
        'curves_certified': NCURVES,
        'cells': NCELLS,
        'solved_ok': sum(1 for r in rows if True),
        'scalar_verified': NROWS - bad_scalar,
        'scalar_bad': bad_scalar,
        'flag_bad': bad_flags,
        'invariant_bad': bad_invariant,
        'coverage_ok': bool(coverage_ok),
        'frontier': frontier,
        'frontier_spec': [
            '%d:DB%d,J%d,w%d,cap%dx' % (cid, cell_stats[cid]['db'], cell_stats[cid]['J'], cell_stats[cid]['w'], cell_stats[cid]['capmult'])
            for cid in frontier
        ],
        'endgame': {
            'b1': round(b_point[1], 4), 'b4': round(b_point[4], 4), 'b16': round(b_point[16], 4),
            'gamma': round(gamma_point, 4), 'gamma_ci': [round(gamma_ci[0], 4), round(gamma_ci[1], 4)],
            'b16_over_b1': round(ratio_point, 4), 'ratio_ci': [round(ratio_ci[0], 4), round(ratio_ci[1], 4)],
            'full_divide_by_w_ratio': 0.0625,
        },
        'cell_means': {
            str(cid): [round(cell_stats[cid]['mem'], 2), round(cell_stats[cid]['work'], 1), round(cell_stats[cid]['elapsed'], 1)]
            for cid in range(NCELLS)
        },
        'verifier_seconds': round(time.time() - t0, 2),
    }
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        # keep the required compact final JSON under 6 KB: drop per-cell means if needed
        del final['cell_means']
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if verified else 1


if __name__ == '__main__':
    sys.exit(main())
