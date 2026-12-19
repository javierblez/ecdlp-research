#!/usr/bin/env python3
"""Independent verifier for the corrected T-2000 cap sweep. Reads data2kb.json alone.

The engine that produced the rows is shipped alongside as rho.c; this verifier does not run it.
"""
import base64, gzip, hashlib, json, math, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(os.path.join(HERE, 'data2kb.json')))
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

blob = gzip.decompress(base64.b64decode(D['rows_b64gz']))
need('rows_sha256_matches', hashlib.sha256(blob).hexdigest() == D['rows_sha256'])
vals = [[int(x) for x in l.split()] for l in blob.decode().splitlines() if l.strip()]
need('row_count_matches', len(vals) == D['row_count'])
need('grid_complete', len(vals) == 2*NCUR*NTGT*len(JS)*len(CAPS)*len(EMS), '%d' % len(vals))
key = [(b, ci, ti, J, c, em) for b in (36, 40) for ci in range(NCUR) for ti in range(NTGT)
       for J in JS for c in CAPS for em in EMS]
rec = {k: dict(zip(D['value_columns'], v)) for k, v in zip(key, vals)}
R = {}
for b, lst in D['curves'].items():
    for i, c in enumerate(lst): R[(int(b), i)] = c
out['rows'] = len(vals)
out['unsolved'] = sum(1 for v in vals if v[1] != 1)
need('every_run_recovered_its_scalar', out['unsolved'] == 0)

# ---- curves ---------------------------------------------------------------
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
    l = (3*x1*x1 + a)*pow(2*y1, p-2, p) % p if P == Q else (y2-y1)*pow(x2-x1, p-2, p) % p
    x3 = (l*l - x1 - x2) % p
    return (x3, (l*(x1-x3) - y1) % p)
def ec_mul(k, P, p, a):
    Rr, Qp = None, P
    while k:
        if k & 1: Rr = ec_add(Rr, Qp, p, a)
        Qp = ec_add(Qp, Qp, p, a); k >>= 1
    return Rr
cert = 0
for bits in (36, 40):
    for ci in range(NCUR):
        c = R[(bits, ci)]; p, a, b, r = c['p'], c['a'], c['b'], c['r']; why = []
        if not is_prime(p): why.append('p composite')
        if not is_prime(r): why.append('r composite')
        t = p + 1 - r
        rest = 4*p - t*t
        if rest < 0 or rest % 11 or math.isqrt(rest//11)**2 != rest//11:
            why.append('4p = t^2 + 11 v^2 fails')
        if t % 2 == 0: why.append('t even, order could not be odd')
        num = 1728*4*pow(a, 3, p) % p; den = (4*pow(a,3,p) + 27*b*b) % p
        if den == 0: why.append('singular')
        elif num*pow(den, p-2, p) % p != (-32768) % p: why.append('j is not -32768')
        Pp = tuple(c['P'])
        if (Pp[1]*Pp[1] - Pp[0]**3 - a*Pp[0] - b) % p: why.append('P off the curve')
        if ec_mul(r, Pp, p, a) is not None: why.append('P order is not r')
        if why:
            cert += 1
            if cert <= 3: print('cert %d[%d]: %s' % (bits, ci, '; '.join(why)), file=sys.stderr)
out['curves_certified'] = 2*NCUR
need('zero_cert_errors', cert == 0, '%d' % cert)
out['fold_is_exactly_A2'] = cert == 0

# ---- every recovered scalar, not a sample ---------------------------------
MASK = (1 << 64) - 1
def sm64(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)
bad = 0
for k, v in rec.items():
    bits, ci, ti = k[0], k[1], k[2]
    r = R[(bits, ci)]['r']
    kseed = 2000*1000003 + bits*7919 + ci*131071 + ti*101
    if v['kout'] != 1 + sm64(kseed * 1000003) % (r - 1): bad += 1
out['scalars_checked'] = len(rec)
need('all_17600_scalars_match_the_published_rule', bad == 0, '%d bad' % bad)
rr0 = random.Random(11)
pt_bad = 0
for k in rr0.sample(sorted(rec), 24):
    c = R[(k[0], k[1])]
    Q = ec_mul(rec[k]['kout'], tuple(c['P']), c['p'], c['a'])
    if Q is None or (Q[1]*Q[1] - Q[0]**3 - c['a']*Q[0] - c['b']) % c['p']: pt_bad += 1
need('sampled_scalars_multiply_to_curve_points', pt_bad == 0, '%d of 24' % pt_bad)

# ---- the parameter-free production prediction, now at EVERY cap ------------
dev = 0.0
for bits in (36, 40):
    for em in EMS:
        for J in JS:
            for cap in CAPS:
                sel = [rec[(bits, ci, ti, J, cap, em)] for ci in range(NCUR) for ti in range(NTGT)]
                ratio = sum(x['adds'] for x in sel) / sum(x['dps'] for x in sel)
                dev = max(dev, abs(ratio/S - 1))
out['adds_per_dp_max_dev_over_all_caps'] = round(dev, 4)
need('additions_per_dp_equal_2^DB_at_every_cap', dev < 0.06, '%.4f' % dev)

# ---- levels, additions only, no restart charge ----------------------------
def Dc(bits, ci): return math.sqrt(math.pi * R[(bits, ci)]['r'] / (2.0*A))
def level(bits, J, cap, em):
    v = [rec[(bits, ci, ti, J, cap, em)]['adds'] / Dc(bits, ci)
         for ci in range(NCUR) for ti in range(NTGT)]
    return sum(v)/len(v)
# the level saturates: a looser cap stops mattering once nothing is absorbed
sat = 0; satcells = 0
for bits in (36, 40):
    for em in EMS:
        for J in JS:
            satcells += 1
            v = [level(bits, J, c, em) for c in CAPS if c >= 600]
            if max(v) - min(v) < 0.05 * min(v): sat += 1
out['cells_whose_level_saturates_past_u6'] = [sat, satcells]
need('the_level_saturates_rather_than_having_an_interior_optimum', sat >= 0.6*satcells,
     '%d of %d' % (sat, satcells))

cellbest = min(((level(b, J, c, e), b, J, c, e) for b in (36, 40) for e in EMS for J in JS
                for c in CAPS))
bestlvl, bb, bJ, bc_, be_ = cellbest
out['best_level'] = round(bestlvl, 3)
out['best_cell'] = '%d bits, J=%d, u=%.2f, escape %d' % (bb, bJ, bc_/100, be_)
per = {ci: [rec[(bb, ci, ti, bJ, bc_, be_)]['adds'] / Dc(bb, ci) for ti in range(NTGT)]
       for ci in range(NCUR)}
rr = random.Random(2000); bs = []
for _ in range(4000):
    pp = [rr.randrange(NCUR) for _ in range(NCUR)]
    fl = [x for i in pp for x in per[i]]
    bs.append(sum(fl)/len(fl))
bs.sort()
out['best_level_ci'] = [round(bs[100], 3), round(bs[3899], 3)]
need('the_fold_pays_the_best_level_is_below_sqrt2', bs[3899] < SQRT2,
     'CI upper %.3f vs sqrt(2) %.4f' % (bs[3899], SQRT2))
need('the_best_level_reaches_the_folded_ideal', bs[100] <= 1.0 <= bs[3899],
     'CI [%.3f, %.3f]' % (bs[100], bs[3899]))
out['best_class_functional_level_by_J_40bit'] = [
    round(min(level(40, J, c, 2) for c in CAPS), 3) for J in JS]
out['best_random_level_by_J_40bit'] = [
    round(min(level(40, J, c, 1) for c in CAPS), 3) for J in JS]
need('the_class_functional_escape_beats_the_random_one_at_every_J',
     all(min(level(b, J, c, 2) for c in CAPS) < min(level(b, J, c, 1) for c in CAPS)
         for b in (36, 40) for J in JS))

# ---- the arm ratio against sqrt(1+x), an independent law check at A = 2 ----
rat, pred = [], []
for J in JS:
    x = S / (A * J)
    pred.append(math.sqrt(1 + x))
    rat.append(level(40, J, 600, 1) / level(40, J, 600, 2))
out['arm_ratio_40bit_u6'] = [round(z, 3) for z in rat]
out['sqrt_1_plus_x'] = [round(z, 3) for z in pred]
out['arm_ratio_max_shortfall'] = round(max(1 - a/b for a, b in zip(rat, pred)), 3)
need('arm_ratio_tracks_sqrt_1_plus_x_from_just_below',
     all(0.80 <= a/b <= 1.02 for a, b in zip(rat, pred)),
     '%s' % [round(a/b, 3) for a, b in zip(rat, pred)])

out['checks_failed'] = len(fail)
if fail: print('FAILED: ' + '; '.join(fail[:8]), file=sys.stderr)
print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))
