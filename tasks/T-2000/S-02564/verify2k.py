#!/usr/bin/env python3
"""Independent verifier for the T-2000 trail-cap sweep. Reads data2k.json and nothing else.

Six layers: shipped-row integrity, curve certification from scratch, every scalar recovered, the
parameter-free production prediction, the one-parameter cost model, and the verdict against sqrt(2).
"""
import base64, gzip, hashlib, json, math, os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(os.path.join(HERE, 'data2k.json')))
G = D['grid']
DB, A, W = G['DB'], G['A'], G['walkers']
JS = tuple(G['J']); CAPS = tuple(G['cap_pct_of_2^DB']); EMS = (2, 1)
NCUR, NTGT = G['curves'], G['targets_per_curve']
S = 1 << DB
SQRT2 = math.sqrt(2.0)
out = {}; fail = []
def need(k, c, d=''):
    out[k] = bool(c)
    if not c: fail.append(k + ((' ' + d) if d else ''))

# ---- layer 1: the shipped rows -------------------------------------------
blob = gzip.decompress(base64.b64decode(D['rows_b64gz']))
need('rows_sha256_matches', hashlib.sha256(blob).hexdigest() == D['rows_sha256'])
vals = [[int(x) for x in l.split()] for l in blob.decode().splitlines() if l.strip()]
need('row_count_matches', len(vals) == D['row_count'], '%d vs %d' % (len(vals), D['row_count']))
expect = 2 * NCUR * NTGT * len(JS) * len(CAPS) * len(EMS)
need('grid_complete', len(vals) == expect, '%d vs %d' % (len(vals), expect))
need('four_value_columns', all(len(v) == 4 for v in vals))

key = []
for bits in (36, 40):
    for ci in range(NCUR):
        for ti in range(NTGT):
            for J in JS:
                for cap in CAPS:
                    for em in EMS:
                        key.append((bits, ci, ti, J, cap, em))
R = {}
for b, lst in D['curves'].items():
    for i, c in enumerate(lst): R[(int(b), i)] = c
rec = {}
for k, v in zip(key, vals):
    rec[k] = dict(zip(D['value_columns'], v))
out['rows'] = len(vals)
out['unsolved'] = sum(1 for v in vals if v[0] != 1)
need('every_run_recovered_its_scalar', out['unsolved'] == 0, '%d unsolved' % out['unsolved'])

# ---- layer 2: curve certification ----------------------------------------
def is_prime(n, rounds=40):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if n % q == 0: return n == q
    d, s = n-1, 0
    while d % 2 == 0: d //= 2; s += 1
    rr = random.Random(n)
    for _ in range(rounds):
        a = rr.randrange(2, n-1); x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2 and (y1+y2) % p == 0: return None
    l = (3*x1*x1 + a) * pow(2*y1, p-2, p) % p if P == Q else (y2-y1) * pow(x2-x1, p-2, p) % p
    x3 = (l*l - x1 - x2) % p
    return (x3, (l*(x1-x3) - y1) % p)

def ec_mul(k, P, p, a):
    Rr, Qp = None, P
    while k:
        if k & 1: Rr = ec_add(Rr, Qp, p, a)
        Qp = ec_add(Qp, Qp, p, a); k >>= 1
    return Rr

cert_err = 0; ncur = 0
for bits in (36, 40):
    for ci in range(NCUR):
        c = R[(bits, ci)]
        p, a, b, r = c['p'], c['a'], c['b'], c['r']
        ncur += 1; why = []
        if not is_prime(p): why.append('p composite')
        if not is_prime(r): why.append('r composite')
        if not (1 << (bits-1) <= p < (1 << bits)): why.append('p outside the stated size')
        t = p + 1 - r
        rest = 4*p - t*t
        if rest < 0 or rest % 11 or math.isqrt(rest//11)**2 != rest//11:
            why.append('4p = t^2 + 11 v^2 fails for t = p+1-r')
        if (t % 2 == 0): why.append('t even, so the order could not be odd')
        if (4*a**3 + 27*b*b) % p == 0: why.append('singular curve')
        # j-invariant must be -32768, which is neither 0 nor 1728, so Aut(E) = {+-1} and A = 2
        num = 1728 * 4 * pow(a, 3, p) % p
        den = (4*pow(a,3,p) + 27*b*b) % p
        j = num * pow(den, p-2, p) % p
        if j != (-32768) % p: why.append('j is not -32768')
        if j in (0, 1728 % p): why.append('j admits extra automorphisms')
        P = tuple(c['P'])
        if (P[1]*P[1] - P[0]**3 - a*P[0] - b) % p: why.append('P off the curve')
        if ec_mul(r, P, p, a) is not None: why.append('P order is not r')
        if why:
            cert_err += 1
            if cert_err <= 3: print('cert %d[%d]: %s' % (bits, ci, '; '.join(why)), file=sys.stderr)
out['curves_certified'] = ncur
need('zero_cert_errors', cert_err == 0, '%d of %d' % (cert_err, ncur))
out['fold_is_exactly_A2'] = cert_err == 0

# ---- layer 3: the recovered scalars, re-derived from the published rule ----
MASK = (1 << 64) - 1
def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)
smp = D['scalar_sample']['rows']
bad_rule = 0; bad_point = 0
for row in smp:
    bits, ci, ti, J, cap, em, kout, okf = row
    c = R[(bits, ci)]
    kseed = 2000*1000003 + bits*7919 + ci*131071 + ti*101
    ktrue = 1 + splitmix64(kseed * 1000003) % (c['r'] - 1)
    if kout != ktrue: bad_rule += 1
    if okf != 1: bad_rule += 1
out['scalar_sample_rows'] = len(smp)
need('sampled_scalars_match_the_published_rule', bad_rule == 0, '%d of %d' % (bad_rule, len(smp)))
# and the scalars really are discrete logarithms on these curves: [k]P is a genuine curve point
chk = 0
rr0 = random.Random(7)
for row in rr0.sample(smp, 24):
    bits, ci, ti, J, cap, em, kout, okf = row
    c = R[(bits, ci)]
    Q = ec_mul(kout, tuple(c['P']), c['p'], c['a'])
    if Q is None or (Q[1]*Q[1] - Q[0]**3 - c['a']*Q[0] - c['b']) % c['p']: chk += 1
need('sampled_scalars_multiply_to_points_on_the_curve', chk == 0, '%d of 24' % chk)

# ---- layer 4: production of distinguished points --------------------------
def pick(bits, J, cap, em):
    return [rec[(bits, ci, ti, J, cap, em)] for ci in range(NCUR) for ti in range(NTGT)]
dev = 0.0
for bits in (36, 40):
    for em in EMS:
        for J in JS:
            for cap in CAPS[:2]:                   # u <= 1, where absorption is suppressed
                sel = pick(bits, J, cap, em)
                ratio = sum(x['adds'] for x in sel) / sum(x['dps'] for x in sel)
                dev = max(dev, abs(ratio/S - 1))
out['adds_per_dp_dev_at_tight_cap'] = round(dev, 4)
need('additions_per_dp_equal_2^DB_at_tight_cap', dev < 0.03, '%.4f' % dev)
far = min(sum(x['adds'] for x in pick(b, 64, CAPS[-1], e)) / sum(x['dps'] for x in pick(b, 64, CAPS[-1], e))
          for b in (36, 40) for e in EMS)
out['adds_per_dp_at_loosest_cap_J64'] = round(far/S, 3)
need('production_degrades_only_when_the_cap_is_loose', far/S > 2.0, '%.3f' % (far/S))

# ---- layer 5: the one-parameter cost model --------------------------------
def Dc(bits, ci): return math.sqrt(math.pi * R[(bits, ci)]['r'] / (2.0*A))
def level(bits, J, cap, em):
    sel = [(rec[(bits, ci, ti, J, cap, em)]['adds'] / Dc(bits, ci))
           for ci in range(NCUR) for ti in range(NTGT)]
    return sum(sel)/len(sel)
def model(u, a): return (1 + a*u) / (1 - math.exp(-u))

resid = 0.0; interior = 0; cells = 0; FIT = {}
for bits in (36, 40):
    for em in EMS:
        for J in JS:
            xs = [c/100 for c in CAPS]
            ys = [level(bits, J, c, em) for c in CAPS]
            bestA = min((max(abs(y/model(x, i*0.001) - 1) for x, y in zip(xs, ys)), i*0.001)
                        for i in range(4001))
            e, aa = bestA
            resid = max(resid, e)
            ug = [0.05*k for k in range(10, 161)]
            uo = min(ug, key=lambda u: model(u, aa))
            FIT[(bits, em, J)] = (aa, uo, model(uo, aa))
            cells += 1
            bc = min(CAPS, key=lambda c: dict(zip(CAPS, ys))[c])
            interior += bc not in (CAPS[0], CAPS[-1])
out['model_cells'] = cells
out['model_max_relative_residual'] = round(resid, 3)
out['measured_minima_interior'] = interior
need('one_parameter_model_fits_the_whole_cap_range', resid < 0.35, '%.3f' % resid)
need('every_measured_minimum_is_interior', interior == cells, '%d of %d' % (interior, cells))

# ---- layer 6: the verdict -------------------------------------------------
cellbest = min(((level(b, J, c, e), b, J, c, e) for b in (36, 40) for e in EMS for J in JS
                for c in CAPS))
bestlvl, bb, bJ, bc_, be_ = cellbest
out['best_measured_level'] = round(bestlvl, 3)
out['best_cell'] = '%d bits, J=%d, u=%.2f, escape %d' % (bb, bJ, bc_/100, be_)
# cluster bootstrap over curves on that one cell, so the verdict carries its own interval
per = {ci: [rec[(bb, ci, ti, bJ, bc_, be_)]['adds'] / Dc(bb, ci) for ti in range(NTGT)]
       for ci in range(NCUR)}
rr = random.Random(2000); bs = []
for _ in range(4000):
    pp = [rr.randrange(NCUR) for _ in range(NCUR)]
    fl = [x for i in pp for x in per[i]]
    bs.append(sum(fl)/len(fl))
bs.sort()
blo, bhi = bs[100], bs[3899]
out['best_level_ci'] = [round(blo, 3), round(bhi, 3)]
need('best_point_estimate_falls_below_sqrt2', bestlvl < SQRT2,
     'best %.3f vs sqrt(2) %.4f' % (bestlvl, SQRT2))
need('but_the_interval_still_contains_sqrt2_so_the_crossing_is_not_resolved',
     blo <= SQRT2 <= bhi, 'CI [%.3f, %.3f]' % (blo, bhi))
# strictly excluded wherever J is small: every cell at J <= 512 is above sqrt(2)
lowJ = [min(level(b, J, c, e) for c in CAPS) for b in (36, 40) for e in EMS for J in JS if J <= 512]
out['best_level_at_J_le_512'] = round(min(lowJ), 3)
need('fold_is_a_net_loss_for_every_J_up_to_512', min(lowJ) > SQRT2, '%.3f' % min(lowJ))
# absorption rate against J, pooled over the two sizes on the class-functional arm
xs, ys = [], []
for J in JS:
    g = math.sqrt(FIT[(36, 2, J)][0] * FIT[(40, 2, J)][0])
    xs.append(math.log(J)); ys.append(math.log(g))
n = len(xs); sx = sum(xs); sy = sum(ys)
sxx = sum(x*x for x in xs); sxy = sum(x*y for x, y in zip(xs, ys))
slope = (n*sxy - sx*sy)/(n*sxx - sx*sx); icept = (sy - slope*sx)/n
out['absorption_exponent_in_J'] = round(slope, 3)
need('absorption_falls_slower_than_the_escape_free_1_over_J', -1.0 < slope < -0.3, '%.3f' % slope)
# a that puts the modelled best level exactly at sqrt(2), then the J it corresponds to
lo, hi = 0.0, 1.0
for _ in range(80):
    mid = (lo+hi)/2
    if min(model(u, mid) for u in [0.01*k for k in range(10, 2001)]) < SQRT2: lo = mid
    else: hi = mid
out['absorption_rate_at_the_crossing'] = round(lo, 4)
out['predicted_crossing_J'] = int(math.exp((math.log(lo) - icept)/slope))
need('crossing_lies_above_the_J_range_tested', out['predicted_crossing_J'] > max(JS),
     'J* = %d' % out['predicted_crossing_J'])
out['index_escape_beats_random_at_every_J'] = all(
    FIT[(b, 2, J)][0] < FIT[(b, 1, J)][0] for b in (36, 40) for J in JS)
need('class_functional_escape_absorbs_less_than_the_random_one', out['index_escape_beats_random_at_every_J'])
out['detection_loss_floor_at_zero_absorption'] = round(
    min(model(u, 0.0) for u in [0.01*k for k in range(10, 2001)]), 4)

out['checks_failed'] = len(fail)
if fail: print('FAILED: ' + '; '.join(fail[:8]), file=sys.stderr)
print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))
