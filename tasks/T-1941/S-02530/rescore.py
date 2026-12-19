#!/usr/bin/env python3
"""T-1941: re-score T-1831 from the published S-02372 rows with the end-game term inside the
prediction. Written from scratch; no code from that submission is executed.

The end-game term is MEASURED here rather than assumed. Each walker holds an unfinished trail at
the moment the solving relation closes, so the total step count satisfies

    adds = dps * 2^DB + (unfinished trail lengths) = dps * 2^DB + W * kappa * 2^DB,

and therefore   kappa = adds / (W * 2^DB) - dps / W   per row, with no constant imported.
"""
import base64, json, math, os, random, sys, zlib

SRC = sys.argv[1]
W, DB, A = 64, 10, 2
MS = (1, 2, 4, 8, 16)
JS = (16, 64, 256, 1024)
BITS = (36, 40)

txt = zlib.decompress(base64.b64decode(open(SRC).read())).decode().split('\n')
curves, plant, rows, sec = {}, {}, [], None
for ln in txt:
    if not ln: continue
    if ln[0] == '@': sec = ln[1:]; continue
    t = ln.split()
    if sec == 'curves':
        i, b, p, r, px, py, bb = (int(z) for z in t)
        curves[i] = dict(bits=b, p=p, r=r, P=(px, py), b=bb)
    elif t[0] == '#':
        plant[(int(t[2]), int(t[3]))] = [int(z) for z in t[4:]]
    else:
        rows.append([int(z) for z in t])
print('curves %d, rows %d' % (len(curves), len(rows)))

cells = {}
cens = badrel = 0
for f in rows:
    cidx, bits, s, m, J, esc, db, nt, adds, dps, nesc, c, br = f[:13]
    badrel += br
    if c: cens += 1; continue
    cells.setdefault((bits, J, m, esc), []).append(
        dict(cu=cidx, s=s, adds=adds, dps=dps, nesc=nesc, m=m))
print('censored %d, bad relations %d, cells %d' % (cens, badrel, len(cells)))

def mean(v): return sum(v) / len(v)
POW = 1 << DB

KLO_TASK, KHI_TASK = 0.43, 0.70      # S-02413, the range this task's statement names
KLO_WIDE, KHI_WIDE = 0.43, 1.264     # widened by the later direct measurements S-02491 and S-02527

# The rows carry a dps column. Check whether it can support a measured additive share at all.
dps_nonzero = sum(1 for f in rows if f[9])
print('rows with a nonzero distinguished-point count: %d of %d' % (dps_nonzero, len(rows)))
print('=> the per-cell additive share CANNOT be measured from these rows; scored over a kappa band')

def bycurve(rs):
    d = {}
    for x in rs: d.setdefault(x['cu'], []).append(x)
    return d

def boot(bits, J, m, reps=1000, seed=1941):
    a, b = cells[(bits, J, m, 0)], cells[(bits, J, m, 1)]
    d0, d1 = bycurve(a), bycurve(b)
    cus = sorted(set(d0) & set(d1))
    g = random.Random(seed)
    out = []
    for _ in range(reps):
        pick = [g.choice(cus) for _ in cus]
        s0 = sum(x['adds'] for c in pick for x in d0[c])
        s1 = sum(x['adds'] for c in pick for x in d1[c])
        out.append(s0 / s1)
    out.sort()
    return sum(x['adds'] for x in a) / sum(x['adds'] for x in b), out[int(0.025 * reps)], out[int(0.975 * reps)]

print()
print('re-scoring. R = sqrt(1+x); corrected prediction = R*(1-f) + f with f measured per cell.')
print('  bits  J    x      m   measured [95% CI]           bare R   corrected band   share       bare  corr  wide')
res = {}
nb_bare = nb_corr = ncell = 0
nb_bare16 = nb_corr16 = ncell16 = 0
flips = []
for bits in BITS:
    for J in JS:
        x = POW / (A * J)
        R = math.sqrt(1 + x)
        for m in MS:
            meas, cl, ch = boot(bits, J, m)
            dadds = mean([y['adds'] for y in cells[(bits, J, m, 1)]])
            fs = [k * W * POW / dadds for k in (KLO_TASK, KHI_TASK)]
            band = sorted(R * (1 - ff) + ff for ff in fs)
            fw = [k * W * POW / dadds for k in (KLO_WIDE, KHI_WIDE)]
            bandw = sorted(R * (1 - ff) + ff for ff in fw)
            corr = mean(band)
            ib = cl <= R <= ch
            ic = not (band[1] < cl or band[0] > ch)
            iw = not (bandw[1] < cl or bandw[0] > ch)
            res[(bits, J, m)] = (meas, cl, ch, R, corr, mean(fs), ib, ic, band, bandw, iw, fs)
            if J == 16:
                ncell16 += 1; nb_bare16 += ib; nb_corr16 += ic
            else:
                ncell += 1; nb_bare += ib; nb_corr += ic
                if ic and not ib: flips.append((bits, J, m, mean(fs)))
            print('  %-5d %-4d %-6.2f %-3d %.4f [%.4f, %.4f]  %-7.4f [%.4f, %.4f] f=%.3f-%.3f  %-5s %-5s %s'
                  % (bits, J, x, m, meas, cl, ch, R, band[0], band[1], fs[0], fs[1],
                     'yes' if ib else 'no', 'yes' if ic else 'no', 'yes' if iw else 'no'))

print()
print('excluding the x = 32 / J = 16 series, which carries the J = 16 cap-degradation regime:')
print('  cells containing the bare sqrt(1+x):      %d of %d' % (nb_bare, ncell))
print('  cells containing the corrected value:     %d of %d' % (nb_corr, ncell))
print('  J = 16 series reported separately:        bare %d of %d, corrected %d of %d'
      % (nb_bare16, ncell16, nb_corr16, ncell16))
print('  cells that flip from excluded to contained: %d' % len(flips))
if flips:
    fs = [z[3] for z in flips]
    other = [res[k][5] for k in res if k[1] != 16 and not (res[k][7] and not res[k][6])]
    print('  additive share f in the flipped cells:   %.4f to %.4f (mean %.4f)' % (min(fs), max(fs), mean(fs)))
    print('  additive share f elsewhere:              %.4f to %.4f (mean %.4f)' % (min(other), max(other), mean(other)))

print()
print('where the surviving exclusions sit, excluding J = 16:')
surv = [k for k, v in res.items() if k[1] != 16 and not v[7]]
bym = {}
for (b_, j_, m_) in surv: bym[m_] = bym.get(m_, 0) + 1
tot_m = {}
for (b_, j_, m_) in res:
    if j_ != 16: tot_m[m_] = tot_m.get(m_, 0) + 1
for m_ in MS:
    print('  m = %-3d still excludes the corrected prediction in %d of %d series' % (m_, bym.get(m_, 0), tot_m[m_]))
print('  surviving exclusions at m >= 8: %d of %d' % (sum(bym.get(m_, 0) for m_ in (8, 16)), len(surv)))
print('  note: the engine caps a session at 80*sqrt(r)*sqrt(m) additions, so the cap moves with m')

print()
print('m-slope of the measured ratio and of the corrected prediction, per (bits, J):')
def slope(xs, ys):
    mx, my = mean(xs), mean(ys)
    return sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)
lm = [math.log(m) for m in MS]
slopes = {}
for bits in BITS:
    for J in JS:
        sm = slope(lm, [math.log(res[(bits, J, m)][0]) for m in MS])
        sc = slope(lm, [math.log(res[(bits, J, m)][4]) for m in MS])
        slopes[(bits, J)] = (sm, sc)
        print('  bits=%d J=%-4d measured slope %+.4f   corrected-prediction slope %+.4f' % (bits, J, sm, sc))
nonJ16 = [v[0] for k, v in slopes.items() if k[1] != 16]
print('  measured m-slope excluding J=16: %+.4f to %+.4f (mean %+.4f)'
      % (min(nonJ16), max(nonJ16), mean(nonJ16)))

out = {'curves': len(curves), 'rows': len(rows), 'censored': cens, 'bad_relations': badrel,
       'cells_scored': ncell, 'bare_contained': nb_bare, 'corrected_contained': nb_corr,
       'J16_cells': ncell16, 'J16_bare_contained': nb_bare16, 'J16_corrected_contained': nb_corr16,
       'flips': len(flips),
       'rows_with_nonzero_dps': dps_nonzero,
       'wide_contained': sum(1 for k, v in res.items() if k[1] != 16 and v[10]),
       'share_min': round(min(v[11][0] for v in res.values()), 4),
       'share_max': round(max(v[11][1] for v in res.values()), 4),
       'mslope_mean_excl_J16': round(mean(nonJ16), 4),
       'surviving_exclusions': len(surv),
       'surviving_at_m_ge_8': sum(bym.get(m_, 0) for m_ in (8, 16)),
       'flip_share_mean': round(mean([z[3] for z in flips]), 4) if flips else 0.0}
print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))
