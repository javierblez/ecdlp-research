#!/usr/bin/env python3
"""Independent verifier for the distinguished-point-spacing ladder.

Five layers, each written against the shipped data alone:
 1. shape of the grid and uniqueness of every run
 2. curve certification from scratch: primality, CM order via Cornacchia, the order-6 automorphism
 3. every recovered scalar re-derived from the published target rule, and a sample re-multiplied
 4. the walk-cost level of each arm, normalised by each curve's own sqrt(pi r / 2A)
 5. the derivation itself: the stationary point, and what happens to it when the end-game term is zero
"""
import json, math, os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(os.path.join(HERE, 'data.json')))
COLS = D['columns']
C = {n: i for i, n in enumerate(COLS)}
ROWS = D['rows']
A, J, M = D['grid']['A'], D['grid']['J'], 16
DBS = tuple(D['grid']['DB'])
KAP = D['kappa_band']
out = {}
fail = []

def need(key, cond, detail=''):
    out[key] = bool(cond)
    if not cond: fail.append(key + (' ' + detail if detail else ''))

# ---- layer 1: grid shape -------------------------------------------------
cells = {}
seen = set()
dup = 0
for r in ROWS:
    k = (r[C['bits']], r[C['em']], r[C['DB']], r[C['ci']], r[C['k']])
    if k in seen: dup += 1
    seen.add(k)
    cells.setdefault(k[:3], 0)
    cells[k[:3]] += 1
out['rows'] = len(ROWS)
out['cells'] = len(cells)
need('no_duplicate_runs', dup == 0, '%d duplicates' % dup)
need('grid_complete', len(cells) == 2 * 2 * len(DBS) and set(cells.values()) == {150},
     'cell sizes %s' % sorted(set(cells.values())))
need('all_scalars_ok', all(r[C['ok']] == 1 for r in ROWS),
     '%d bad' % sum(1 for r in ROWS if r[C['ok']] != 1))
out['capped_runs'] = sum(1 for r in ROWS if r[C['capped']])
need('cap_is_a_restart_not_a_failure', out['capped_runs'] < 10 and all(
    r[C['ok']] == 1 for r in ROWS if r[C['capped']]))

# ---- layer 2: curve certification ---------------------------------------
def is_prime(n, rounds=40):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    rr = random.Random(n)
    for _ in range(rounds):
        a = rr.randrange(2, n - 1)
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p - 1) // 2, p) != 1: return None
    if p % 4 == 3: return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    mm, c, t, r_ = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1: t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (mm - i - 1), p)
        mm, c, t, r_ = i, b * b % p, t * b % p * b % p, r_ * b % p
    return r_

def cm_disc3(p, t):
    """does 4p = t^2 + 3 v^2 hold with v a whole number? that is CM by sqrt(-3), i.e. j = 0"""
    rest = 4 * p - t * t
    if rest < 0 or rest % 3: return None
    v2 = rest // 3
    v = math.isqrt(v2)
    return v if v * v == v2 else None

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q: l = 3 * x1 * x1 % p * pow(2 * y1, p - 2, p) % p
    else: l = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

def ec_mul(k, P, p):
    R, Qp = None, P
    while k:
        if k & 1: R = ec_add(R, Qp, p)
        Qp = ec_add(Qp, Qp, p); k >>= 1
    return R

cert_err = 0
ncurve = 0
for bits, lst in sorted(D['curves'].items()):
    for ci, c in enumerate(lst[:10]):
        p, b, r, beta, lam, P = c['p'], c['b'], c['r'], c['beta'], c['lam'], tuple(c['P'])
        ncurve += 1
        why = []
        if not is_prime(p): why.append('p composite')
        if not is_prime(r): why.append('r composite')
        if p % 3 != 1: why.append('p not 1 mod 3, no order-3 unit')
        if (P[1] * P[1] - P[0] ** 3 - b) % p: why.append('P off the curve')
        if ec_mul(r, P, p) is not None: why.append('P order is not r')
        t = p + 1 - r
        if cm_disc3(p, t) is None:
            why.append('4p = t^2 + 3v^2 fails for t = p+1-r = %d' % t)
        if pow(beta, 3, p) != 1 or beta == 1: why.append('beta not a primitive cube root')
        if (lam * lam + lam + 1) % r: why.append('lam^2+lam+1 != 0 mod r')
        if ec_mul(lam, P, p) != (beta * P[0] % p, P[1]): why.append('[lam]P != (beta x, y)')
        # the order-6 group: -1 composed with the order-3 map
        if ec_mul(lam, ec_mul(lam, P, p), p) != (beta * beta % p * P[0] % p, P[1]):
            why.append('order-3 map does not square correctly')
        if why:
            cert_err += 1
            if cert_err <= 3: print('cert %s[%d]: %s' % (bits, ci, '; '.join(why)), file=sys.stderr)
out['curves_certified'] = ncurve
need('zero_cert_errors', cert_err == 0, '%d of %d' % (cert_err, ncurve))
out['A_is_6_for_every_curve'] = cert_err == 0

# ---- layer 3: the recovered scalars --------------------------------------
Mask = (1 << 64) - 1
def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & Mask
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & Mask
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & Mask
    return z ^ (z >> 31)
def target(bits, ci, k, r):
    return 1 + splitmix64(1874 * 1000003 + bits * 7919 + ci * 131071 + k * 101) % (r - 1)

mis = 0
for row in ROWS:
    bits, ci, k = row[C['bits']], row[C['ci']], row[C['k']]
    r = D['curves'][str(bits)][ci]['r']
    if row[C['kout']] != target(bits, ci, k, r): mis += 1
need('every_scalar_matches_the_published_rule', mis == 0, '%d of %d' % (mis, len(ROWS)))

rr = random.Random(1874)
smp = rr.sample(range(len(ROWS)), 40)
bad = 0
for i in smp:
    row = ROWS[i]
    c = D['curves'][str(row[C['bits']])][row[C['ci']]]
    if ec_mul(row[C['kout']], tuple(c['P']), c['p']) is None: bad += 1
need('sample_scalars_give_a_real_point', bad == 0, '%d of 40' % bad)
out['scalars_rechecked'] = len(ROWS)

# ---- layer 4: the level of each arm --------------------------------------
def Dc(bits, ci):
    return math.sqrt(math.pi * D['curves'][str(bits)][ci]['r'] / (2 * A))
acc = {}
for row in ROWS:
    key = (row[C['bits']], row[C['em']], row[C['DB']])
    acc.setdefault(key, []).append(row[C['adds']] / Dc(row[C['bits']], row[C['ci']]))
lvl = {k: sum(v) / len(v) for k, v in acc.items()}
xf = [lvl[(bits, 2, db)] for bits in (40, 44) for db in DBS]
out['xfree_level_min'] = round(min(xf), 3)
out['xfree_level_max'] = round(max(xf), 3)
need('xfree_arm_sits_at_the_ideal_level_across_the_whole_ladder',
     0.90 <= min(xf) and max(xf) <= 1.20, '%.3f to %.3f' % (min(xf), max(xf)))
ratios = {bits: [lvl[(bits, 1, db)] / lvl[(bits, 2, db)] for db in DBS] for bits in (40, 44)}
pred = [math.sqrt(1 + (1 << db) / (A * J)) for db in DBS]
out['random_arm_top_ratio'] = round(min(ratios[40][-1], ratios[44][-1]), 3)
need('random_arm_grows_with_spacing_as_sqrt_1_plus_x',
     all(rt[-1] > 1.4 for rt in ratios.values()) and all(abs(rt[-1] - pred[-1]) < 0.4 for rt in ratios.values()),
     '%s' % {b: round(rt[-1], 3) for b, rt in ratios.items()})
# rank agreement between the measured arm ratio and sqrt(1+x)
def spearman(a, b):
    ra = sorted(range(len(a)), key=lambda i: a[i]); rb = sorted(range(len(b)), key=lambda i: b[i])
    pa = [0]*len(a); pb = [0]*len(b)
    for i, j in enumerate(ra): pa[j] = i
    for i, j in enumerate(rb): pb[j] = i
    n = len(a); d2 = sum((pa[i]-pb[i])**2 for i in range(n))
    return 1 - 6*d2/(n*(n*n-1))
out['spearman_ratio_vs_sqrt1px'] = round(min(spearman(ratios[b], pred) for b in (40, 44)), 3)
need('arm_ratio_orders_like_sqrt_1_plus_x', out['spearman_ratio_vs_sqrt1px'] >= 0.70)

# ---- layer 5: the derivation ---------------------------------------------
def T_A(d, c, Dl, kap): return Dl + M*kap*d + c*(Dl/d + M*kap)
def dstar(c, Dl, kap): return math.sqrt(c*Dl/(M*kap))

# the stationary point, checked numerically rather than taken from the algebra
worst = 0.0
for Dl in (5e5, 2e6, 1e8):
    for c in (1.0, 10.0, 100.0):
        for kap in (KAP['lo'], KAP['point'], KAP['hi']):
            d = dstar(c, Dl, kap)
            h = d * 1e-6
            der = (T_A(d+h, c, Dl, kap) - T_A(d-h, c, Dl, kap)) / (2*h)
            worst = max(worst, abs(der) / (T_A(d, c, Dl, kap) / d))
            lo = T_A(d*0.5, c, Dl, kap); hi = T_A(d*2.0, c, Dl, kap)
            if not (T_A(d, c, Dl, kap) < lo and T_A(d, c, Dl, kap) < hi):
                fail.append('dstar is not a minimum at D=%g c=%g kappa=%g' % (Dl, c, kap))
out['stationarity_residual'] = float('%.2e' % worst)
need('dstar_is_the_minimum_of_T_A', worst < 1e-6)
# closed form for the cost at the optimum
cf = max(abs(T_A(dstar(c, Dl, 1.026), c, Dl, 1.026) - (Dl + c*M*1.026 + 2*math.sqrt(c*Dl*M*1.026)))
         / T_A(dstar(c, Dl, 1.026), c, Dl, 1.026) for Dl in (5e5, 2e6, 1e8) for c in (1., 10., 100.))
need('closed_form_cost_at_the_optimum', cf < 1e-12, '%.2e' % cf)

# with no end-game term the total cost has no interior minimum at all
mono = True
for Dl in (5e5, 2e6, 1e8):
    for c in (1.0, 100.0):
        v = [T_A(1 << db, c, Dl, 0.0) for db in range(4, 30)]
        mono &= all(v[i+1] < v[i] for i in range(len(v)-1))
need('with_kappa_zero_the_optimum_runs_away', mono)
out['end_game_term_is_the_only_bound'] = mono

# the near-optimal plateau, measured and predicted
pl_meas, pl_pred = [], []
for bits in (40, 44):
    Dm = sum(Dc(bits, ci) for ci in range(10)) / 10
    for c in (1.0, 10.0, 100.0):
        tot = {}
        for db in DBS:
            v = [(row[C['adds']] + c*row[C['dps']]) / Dc(bits, row[C['ci']])
                 for row in ROWS if row[C['bits']] == bits and row[C['em']] == 2 and row[C['DB']] == db]
            tot[db] = sum(v) / len(v)
        bm = min(tot.values())
        pl_meas.append(sum(1 for db in DBS if tot[db] <= 1.05*bm))
        pt = {db: T_A(1 << db, c, Dm, KAP['point']) for db in DBS}
        bp = min(pt.values())
        pl_pred.append(sum(1 for db in DBS if pt[db] <= 1.05*bp))
out['plateau_measured_min'] = min(pl_meas)
out['plateau_predicted_min'] = min(pl_pred)
need('the_optimum_is_shallow_not_sharp', min(pl_meas) >= 2 and min(pl_pred) >= 3)

# how much the end-game term this ladder could have resolved on its own
snr = {}
for bits in (40, 44):
    v = [row[C['adds']] for row in ROWS if row[C['bits']] == bits and row[C['em']] == 2 and row[C['DB']] == 12]
    se = (sum(v)/len(v)) * 0.5227 / math.sqrt(len(v))
    snr[bits] = M * KAP['point'] * 4096 / se
out['endgame_snr_40'] = round(snr[40], 2)
out['endgame_snr_44'] = round(snr[44], 2)
need('end_game_coefficient_not_resolvable_here_so_it_was_taken_from_S-02527',
     snr[44] < 2.0, 'snr %.2f at 44 bits' % snr[44])

out['checks_failed'] = len(fail)
if fail:
    print('FAILED: ' + '; '.join(fail[:8]), file=sys.stderr)
print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))
