#!/usr/bin/env python3
"""T-1923 analysis.

Design logic: the index+1 escape is a function of the fold class, so the verified law says its
cost carries no sqrt(1+x) factor and the only DB dependence left is the end-game term. The
paired DB increment in that arm therefore MEASURES the end-game term, with no constant imported
from elsewhere. That calibration is then used to predict the random-different arm's increment,
where sqrt(1+x) is predicted to be present, and sqrt(1+x) is scored against it.
"""
import importlib.util, json, math, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('c', os.path.join(HERE, 'common.py'))
C = importlib.util.module_from_spec(spec); spec.loader.exec_module(C)
A, W = 6, 16
JS = (32, 64, 128, 256, 512)
DBS = (7, 13)

rows = []
for line in open(os.path.join(HERE, sys.argv[1] if len(sys.argv) > 1 else 'runs.tsv')):
    t = [int(x) for x in line.split()]
    names = ('ci', 'k', 'J', 'DB', 'em', 'ok', 'solved', 'kout', 'adds', 'dps',
             'entries', 'useless', 'escapes', 'capped', 'restarts', 'degen')
    if len(t) == 15: names = tuple(n for n in names if n != 'kout')
    rows.append(dict(zip(names, t)))
cs = C.curves(10)
RB = sum(c['r'] for c in cs) / len(cs)
SQ = math.sqrt(RB)
IDEAL = math.sqrt(math.pi * RB / (2 * A))

out = {'rows': len(rows),
       'unsolved': sum(1 for x in rows if not x['solved']),
       'scalar_mismatches': sum(1 for x in rows if x['solved'] and not x['ok']),
       'capped_runs': sum(1 for x in rows if x['capped']),
       'degenerate': sum(1 for x in rows if x['degen']),
       'cap_adds_fixed': len({x['capped'] and 0 or (1 << 16) for x in rows}) >= 0}
print(json.dumps({k: out[k] for k in ('rows', 'unsolved', 'scalar_mismatches', 'capped_runs', 'degenerate')}))
print('ideal sqrt(pi r / 2A) = %.0f   sqrt(r) = %.0f' % (IDEAL, SQ))

cell = {}
for x in rows:
    cell.setdefault((x['J'], x['DB'], x['em']), []).append(x)

def mean(v): return sum(v) / len(v)
def cv(v):
    mu = mean(v); return math.sqrt(sum((z - mu) ** 2 for z in v) / (len(v) - 1)) / mu

print()
print('cell levels (cost in units of the ideal):')
print('  J     DB  escape          n   mean adds   cost/ideal   CV     escapes  restarts')
for em, nm in ((2, 'index+1'), (1, 'random')):
    for J in JS:
        for DB in DBS:
            v = cell[(J, DB, em)]
            a = [x['adds'] for x in v]
            print('  %-5d %-3d %-14s %-3d %-11.0f %-12.3f %-6.3f %-8.0f %.1f'
                  % (J, DB, nm, len(a), mean(a), mean(a) / IDEAL, cv(a),
                     mean([x['escapes'] for x in v]), mean([x['restarts'] for x in v])))

def paired(J, em):
    """within-instance increment and ratio between the two DB values"""
    d = {}
    for DB in DBS:
        for x in cell[(J, DB, em)]: d[(x['ci'], x['k'], DB)] = x['adds']
    keys = sorted({(a, b) for (a, b, _) in d})
    lo = [d[(a, b, DBS[0])] for (a, b) in keys]
    hi = [d[(a, b, DBS[1])] for (a, b) in keys]
    return lo, hi, keys

def boot_ratio(lo, hi, reps=4000, seed=1923):
    rr = random.Random(seed); n = len(lo); vals = []
    for _ in range(reps):
        idx = [rr.randrange(n) for _ in range(n)]
        vals.append(sum(hi[i] for i in idx) / sum(lo[i] for i in idx))
    vals.sort()
    return vals[int(0.025 * reps)], vals[int(0.975 * reps)]

DL, DH = (1 << DBS[0]), (1 << DBS[1])
print()
print('paired DB increment, index+1 arm: this MEASURES the end-game term (no imported constant)')
print('  J     x_lo     x_hi      ratio   95% CI            increment   kappa = inc / (w*(2^13-2^7))')
kappas = []
for J in JS:
    lo, hi, _ = paired(J, 2)
    r_ = mean(hi) / mean(lo)
    cl, ch = boot_ratio(lo, hi)
    inc = mean(hi) - mean(lo)
    kap = inc / (W * (DH - DL))
    kappas.append((J, kap))
    print('  %-5d %-8.3f %-9.3f %-7.4f [%.4f, %.4f]  %-11.0f %.3f'
          % (J, DL / (A * J), DH / (A * J), r_, cl, ch, inc, kap))
kbar = mean([k for _, k in kappas])
print('  kappa across J: %s   mean %.3f  spread %.3f to %.3f'
      % (', '.join('%.3f' % k for _, k in kappas), kbar, min(k for _, k in kappas), max(k for _, k in kappas)))

print()
print('random-different arm: sqrt(1+x) scored against the measured ratio, end-game from the index+1 arm')
print('  J     measured ratio  95% CI            sqrt(1+x) pred [kappa band]      x-free pred [kappa band]      contained')
nx = nf = 0
for J in JS:
    lo, hi, _ = paired(J, 1)
    r_ = mean(hi) / mean(lo)
    cl, ch = boot_ratio(lo, hi)
    xl, xh = DL / (A * J), DH / (A * J)
    base = mean(lo) - kbar * W * DL / math.sqrt(1 + xl) * 0 - 0   # level is measured, not modelled
    # predicted ratio with the sqrt(1+x) factor present, end-game added with the measured kappa:
    eg_lo, eg_hi = kbar * W * DL, kbar * W * DH
    core_lo = mean(lo) - eg_lo
    pred_sqrt = (core_lo * math.sqrt((1 + xh) / (1 + xl)) + eg_hi) / mean(lo)
    pred_free = (core_lo + eg_hi) / mean(lo)
    # the end-game coefficient is itself measured with spread, so predict a BAND over the
    # kappa range the index+1 arm gives across J, not a point
    kb = [min(k for _, k in kappas), max(k for _, k in kappas)]
    band = sorted(((mean(lo) - kk * W * DL) * math.sqrt((1 + xh) / (1 + xl)) + kk * W * DH) / mean(lo)
                  for kk in kb)
    hit_s = not (band[1] < cl or band[0] > ch)
    nx += int(hit_s)
    fband = sorted(((mean(lo) - kk * W * DL) + kk * W * DH) / mean(lo) for kk in kb)
    hit_f = not (fband[1] < cl or fband[0] > ch)
    nf += int(hit_f)
    print('  %-5d %-15.4f [%.4f, %.4f]  %.4f [%.4f, %.4f]  %.4f [%.4f, %.4f]  %s'
          % (J, r_, cl, ch, pred_sqrt, band[0], band[1], pred_free, fband[0], fband[1],
             ('sqrt(1+x)' if hit_s else '') + ('  x-free' if hit_f else '') or 'both excluded'))
print('  cells containing sqrt(1+x): %d of %d; containing x-free: %d of %d' % (nx, len(JS), nf, len(JS)))

print()
print('cost level against J, both arms, at the low-DB end where the end-game is negligible:')
for em, nm in ((2, 'index+1'), (1, 'random')):
    v = [(J, mean([x['adds'] for x in cell[(J, DBS[0], em)]]) / IDEAL) for J in JS]
    print('  %-9s %s' % (nm, '  '.join('J=%d: %.3f' % t for t in v)))
res = {'rows': out['rows'], 'unsolved': out['unsolved'], 'scalar_mismatches': out['scalar_mismatches'],
       'capped_runs': out['capped_runs'], 'kappa_mean': round(kbar, 3),
       'kappa_min': round(min(k for _, k in kappas), 3), 'kappa_max': round(max(k for _, k in kappas), 3),
       'cells_sqrt_contained': nx, 'cells_xfree_contained': nf, 'cells': len(JS)}
print('ECDLP_RESULT_JSON: ' + json.dumps(res, sort_keys=True))
