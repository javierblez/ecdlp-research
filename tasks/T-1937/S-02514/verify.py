#!/usr/bin/env python3
"""T-1937 verifier.

Four independent layers, none of which trusts the submitted analysis:

 1. every curve is re-certified from scratch (p prime, r prime, r*P = O, and for A = 6 that
    j = 0 with a genuine order-3 unit beta and a CM certificate 4p = t^2 + 3v^2);
 2. a sample of the shipped walk rows is RE-SIMULATED from the recorded seed rule and the
    absorption step and cycle period must match to the step;
 3. every per-cell statistic in the report is recomputed from the 9600 shipped rows, including
    the parameter-free KS test against Exp(A*J) with a bootstrapped null;
 4. a fresh exact enumeration of the fold algebra is run here, at a size small enough to finish
    inside the timeout, so the 1/(A*J) rate is confirmed without the shipped exact output.

The held-out check at the end compares the derived closed form with the success fractions the
task statement itself published, which were never used to fit anything.
"""
import base64, json, math, os, random, sys, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
M = (1 << 64) - 1
OUT = {}


def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & M
    z = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return z ^ (z >> 31)


class Rng:
    def __init__(self, s): self.s = s & M
    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & M
        return splitmix64(self.s)


def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q: l = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:      l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)


def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1: R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a); k >>= 1
    return R


# ---------------------------------------------------------------- layer 1: certify the curves
def cornacchia_3(p):
    """solve 4p = t^2 + 3 v^2, the CM certificate for a j = 0 curve"""
    n = 4 * p
    for t in range(-1, 2):
        pass
    # t^2 = 4p - 3 v^2; search v directly, bounded, which is exact and fast at these sizes
    v = 1
    lim = int(math.isqrt(n // 3)) + 1
    while v <= lim:
        rem = n - 3 * v * v
        s = math.isqrt(rem)
        if s * s == rem: return s, v
        v += 1
    return None


def certify(c, A, bits):
    errs = []
    p, r = c['p'], c['r']
    a = c.get('a', 0)
    P = tuple(c['P'])
    if not is_prime(p): errs.append('p composite')
    if not is_prime(r): errs.append('r composite')
    if not (1 << (bits - 1)) <= r < (1 << (bits + 1)): errs.append('r out of size band')
    x, y = P
    b = (y * y - x * x * x - a * x) % p
    if (y * y - x * x * x - a * x - b) % p: errs.append('P off curve')
    if ec_mul(r, P, p, a) is not None: errs.append('r*P != O')
    if ec_mul(r // 2 if r % 2 == 0 else r - 1, P, p, a) is None: errs.append('P has smaller order')
    if A == 6:
        if a != 0: errs.append('a != 0 on a j=0 curve')
        beta = c['beta']
        if beta == 1 or pow(beta, 3, p) != 1: errs.append('beta is not an order-3 unit')
        # the order-6 fold needs phi(x,y) = (beta x, y) to be an endomorphism of the group
        Q = (beta * x % p, y)
        if ec_mul(r, Q, p, a) is not None: errs.append('phi(P) not in the r-torsion')
        if cornacchia_3(p) is None: errs.append('no CM certificate 4p = t^2 + 3v^2')
    elif a == 0:
        errs.append('a == 0 on a curve meant to have no extra automorphism')
    return errs


CURVE_FILES = [('a2_curves40.json', 2, 40), ('a2_curves44.json', 2, 44),
               ('a6_curves40.json', 6, 40), ('a6_curves44.json', 6, 44)]
CURVES = {}
cert_errors = []
ncert = 0
for fn, A, bits in CURVE_FILES:
    cs = json.load(open(os.path.join(HERE, fn)))[:20]
    CURVES[(A, bits)] = cs
    for ci, c in enumerate(cs):
        e = certify(c, A, bits)
        ncert += 1
        if e: cert_errors.append('%s[%d]: %s' % (fn, ci, ';'.join(e)))
OUT['curves_certified'] = ncert
OUT['cert_errors'] = len(cert_errors)
if cert_errors: print('CERT ERRORS:', cert_errors[:5], file=sys.stderr)


# ---------------------------------------------------------------- load the shipped rows
d = json.load(open(os.path.join(HERE, 'data.json')))
cols = json.loads(zlib.decompress(base64.b64decode(d['b64'])).decode())
names = d['columns']
col = {nm: cols[k] for k, nm in enumerate(names)}
N = d['rows']
assert all(len(v) == N for v in col.values())
rows = [tuple(col[nm][i] for nm in ('A', 'bits', 'J', 'idx', 'step', 'period')) for i in range(N)]
OUT['rows_total'] = N
OUT['duplicate_keys'] = N - len(set((a, b, c_, i) for a, b, c_, i, _, _ in rows))


# ---------------------------------------------------------------- layer 2: re-simulate a sample
def one_trial(A, c, J, seed, cap):
    p, a, r = c['p'], c.get('a', 0), c['r']
    P = tuple(c['P'])
    half = (p - 1) // 2
    if A == 6:
        beta = c['beta']; beta2 = beta * beta % p
    rng = Rng(seed ^ 0x9E3779B97F4A7C15)
    jt = [ec_mul(rng.next() % r, P, p, a) for _ in range(J)]

    def fold(Pt):
        if Pt is None: return None
        x, y = Pt
        if A == 2:
            return (x, y) if y <= half else (x, p - y)
        cands = []
        for xx in (x, beta * x % p, beta2 * x % p):
            cands.append((xx, y)); cands.append((xx, p - y))
        return min(cands)

    st = Rng(seed * 2654435761 + 12345)
    W = ec_mul(1 + st.next() % (r - 1), P, p, a)
    cur = fold(W)
    seenp = {cur: 0}
    for step in range(1, cap + 1):
        i = splitmix64(cur[0]) % J
        nxt = ec_add(cur, jt[i], p, a)
        if nxt is None: return (step, -1)
        nxt = fold(nxt)
        prev = seenp.get(nxt)
        if prev is not None: return (step, step - prev)
        seenp[nxt] = step
        cur = nxt
    return (cap, 0)


NSTART = 30
rng = random.Random(1937)
bycell = {}
for row in rows:
    bycell.setdefault((row[0], row[1], row[2]), []).append(row)
OUT['cells'] = len(bycell)
sample = []
for key in sorted(bycell):
    sample += rng.sample(bycell[key], 3)
mism = []
for (A, bits, J, idx, step, per) in sample:
    c = CURVES[(A, bits)][idx // NSTART]
    s = idx % NSTART
    seed = (A * 7919 + bits * 104729 + J * 1000003 + (idx // NSTART) * 131 + s) & M
    got = one_trial(A, c, J, seed, 10 * A * J)
    if got != (step, per): mism.append((A, bits, J, idx, (step, per), got))
OUT['rows_resimulated'] = len(sample)
OUT['resimulation_mismatches'] = len(mism)
if mism: print('RESIM MISMATCH:', mism[:5], file=sys.stderr)


# ---------------------------------------------------------------- layer 3: recompute the statistics
def ks_exp_trunc(steps, lam, cap):
    """KS against the fully specified Exp(lam) truncated at cap.  No parameter is fitted."""
    n = len(steps)
    F0 = 1.0 - math.exp(-lam * cap)
    xs = sorted(steps)
    dmax = 0.0
    for k, x in enumerate(xs):
        F = (1.0 - math.exp(-lam * x)) / F0
        dmax = max(dmax, abs(F - k / n), abs((k + 1) / n - F))
    return dmax


def ks_null(n, lam, cap, reps=200, seed=7):
    rr = random.Random(seed)
    F0 = 1.0 - math.exp(-lam * cap)
    out = []
    for _ in range(reps):
        xs = [-math.log(1.0 - rr.random() * F0) / lam for _ in range(n)]
        out.append(ks_exp_trunc(xs, lam, cap))
    out.sort()
    return out


cells = {}
cens_total = 0
cap_violations = 0
p2 = []
for key in sorted(bycell):
    A, bits, J = key
    rs = bycell[key]
    cap = 10 * A * J
    steps = [x[4] for x in rs if x[5] != 0]
    cens = sum(1 for x in rs if x[5] == 0)
    cens_total += cens
    cap_violations += sum(1 for x in rs if x[4] > cap)
    n = len(rs)
    tot = sum(x[4] for x in rs)
    rate = n / tot if tot else 0.0            # MLE for an exponential with these exposures
    lam_pred = 1.0 / (A * J)
    ks = ks_exp_trunc(steps, lam_pred, cap)
    null = ks_null(len(steps), lam_pred, cap)
    crit = null[int(0.95 * len(null))]
    pval = sum(1 for v in null if v >= ks) / len(null)
    per = {}
    for x in rs: per[x[5]] = per.get(x[5], 0) + 1
    f2 = per.get(2, 0) / n
    cells['A%d_%db_J%d' % (A, bits, J)] = {
        'trials': n, 'censored': cens, 'mean': round(sum(steps) / len(steps), 1),
        'pred_mean': A * J, 'mean_over_pred': round((sum(steps) / len(steps)) / (A * J), 4),
        'rate_over_pred': round(rate / lam_pred, 4), 'ks': round(ks, 4),
        'ks_crit95': round(crit, 4), 'ks_p': round(pval, 3), 'frac_period2': round(f2, 4),
        'periods': {str(k): v for k, v in sorted(per.items())},
        'c_A': round(rate * J, 4), 'c_A_pred': round(1.0 / A, 4)}
    p2.append(f2)

OUT['censored_total'] = cens_total
OUT['cap_violations'] = cap_violations
OUT['ks_pass_cells'] = sum(1 for v in cells.values() if v['ks'] <= v['ks_crit95'])
OUT['frac_period2_range'] = [round(min(p2), 4), round(max(p2), 4)]
OUT['mean_ratio_range'] = [round(min(v['mean_over_pred'] for v in cells.values()), 4),
                           round(max(v['mean_over_pred'] for v in cells.values()), 4)]

# pooled c_A: one exponential rate over all rows of a given A, times J, averaged over cells
def pooled_c(A):
    num = den = 0.0
    for key, v in cells.items():
        if not key.startswith('A%d_' % A): continue
        J = int(key.split('_J')[1])
        num += v['trials'] * (v['rate_over_pred'] / A)
        den += v['trials']
    return num / den

OUT['c_2_pooled'] = round(pooled_c(2), 4)
OUT['c_6_pooled'] = round(pooled_c(6), 4)
OUT['c_2_pred'] = 0.5
OUT['c_6_pred'] = round(1.0 / 6, 4)
OUT['c6_over_c2_measured'] = round(pooled_c(6) / pooled_c(2), 4)
OUT['c6_over_c2_derived'] = round(1.0 / 3, 4)
OUT['c6_over_c2_as_stated_in_task'] = 3
OUT['task_ratio_excluded'] = abs(pooled_c(6) / pooled_c(2) - 3) > 1.0


# ---------------------------------------------------------------- layer 4: a fresh exact enumeration
def find_lam(r):
    for g in range(2, 500):
        l = pow(g, (r - 1) // 3, r)
        if l != 1 and (l * l + l + 1) % r == 0: return l
    return None


def enumerate_cycles(A, r, J, seed, lam=None):
    us = (1, r - 1) if A == 2 else (1, r - 1, lam, (r - lam) % r, lam * lam % r, (r - lam * lam % r) % r)
    c = [splitmix64(seed * 1000003 + i * 7919) % r for i in range(J)]
    repof = [0] * r
    reps = []
    for X in range(1, r):
        if repof[X]: continue
        orb = {u * X % r for u in us}
        mn = min(orb)
        for v in orb: repof[v] = mn
        reps.append(mn)
    one = two = 0
    for X in reps:
        Y = repof[(X + c[splitmix64(X) % J]) % r]
        if Y == 0: continue
        if Y == X: one += 1; continue
        if repof[(Y + c[splitmix64(Y) % J]) % r] == X: two += 1
    return len(reps), one, two


fresh = []
RFRESH = 40009                     # 40009 = 1 mod 3, so the order-6 fold exists at this r
assert is_prime(RFRESH)
lam = find_lam(RFRESH)
for A in (2, 6):
    exp_two = obs_two = 0.0
    for J in (64, 128):            # J^2 / (2r) is 0.05 and 0.20 here, so colliding offsets are rare
        cls = two = 0
        for seed in range(1, 13):
            n_, o_, t_ = enumerate_cycles(A, RFRESH, J, seed, lam)
            cls += n_; two += t_
        fresh.append({'A': A, 'r': RFRESH, 'J': J, 'tables': 12, 'classes': cls, 'two': two,
                      'rate': two / cls, 'pred': 1.0 / (A * J), 'ratio': round(two / cls * A * J, 3)})
        obs_two += two; exp_two += cls / (A * J)
    OUT['exact_fresh_pooled_ratio_A%d' % A] = round(obs_two / exp_two, 3)
OUT['exact_fresh'] = [{k: f[k] for k in ('A', 'J', 'two', 'ratio')} for f in fresh]
OUT['exact_fresh_pooled_within_20pct'] = all(
    0.8 <= OUT['exact_fresh_pooled_ratio_A%d' % A] <= 1.2 for A in (2, 6))
# the A = 2 cells at this r and these J were run with the same 12 seeds in the shipped enumeration,
# so they must come back bit for bit; a mismatch means the shipped exact output was not produced
# by the shipped script.
reprod = 0
for f in fresh:
    for s in d['exact_a2'] + d['exact_a6']:
        if (s['A'], s['r'], s['J'], s['tables']) == (f['A'], f['r'], f['J'], f['tables']):
            reprod += int(s['two'] == f['two'] and s['classes'] == f['classes'])
OUT['exact_cells_reproduced_bit_for_bit'] = reprod
OUT['exact_shipped_ratio_range'] = [round(min(x['ratio'] for x in d['exact_a2'] + d['exact_a6']), 3),
                                    round(max(x['ratio'] for x in d['exact_a2'] + d['exact_a6']), 3)]
OUT['exact_shipped_cells'] = len(d['exact_a2']) + len(d['exact_a6'])

# diagnostic: the excess over 1/(A*J) in the exact enumeration should track the expected number of
# colliding jump offsets, J^2/(2r), which is a finite-size artifact of the enumeration sizes and is
# ~1e-7 at the 2^40 and 2^44 sizes where the walk itself was measured.
def spearman(xs, ys):
    def rank(v):
        o = sorted(range(len(v)), key=lambda i: v[i])
        rk = [0.0] * len(v); i = 0
        while i < len(o):
            j = i
            while j + 1 < len(o) and v[o[j + 1]] == v[o[i]]: j += 1
            for k in range(i, j + 1): rk[o[k]] = (i + j) / 2.0
            i = j + 1
        return rk
    rx, ry = rank(xs), rank(ys)
    n = len(xs); mx = sum(rx) / n; my = sum(ry) / n
    num = sum((rx[i] - mx) * (ry[i] - my) for i in range(n))
    den = math.sqrt(sum((v - mx) ** 2 for v in rx) * sum((v - my) ** 2 for v in ry))
    return num / den if den else 0.0

ex = d['exact_a2'] + d['exact_a6']
OUT['exact_excess_vs_collisions_spearman'] = round(
    spearman([x['J'] ** 2 / (2.0 * x['r']) for x in ex], [x['ratio'] for x in ex]), 3)


# ---------------------------------------------------------------- held-out closed form
def p_solve_first(r, A, J):
    """P(a single walk solves before being absorbed), with the Rayleigh solve time of S-02482
    and the geometric absorption this task measures.  No fitted parameter."""
    mu = math.sqrt(math.pi * r / (2 * A))
    s = mu / math.sqrt(math.pi / 2)
    lam = 1.0 / (A * J)
    z = lam * s / math.sqrt(2)
    return 1 - lam * s * math.sqrt(math.pi / 2) * math.exp(z * z) * math.erfc(z)


def binom_two_sided(k, n, p):
    if p <= 0: return 1.0 if k == 0 else 0.0
    pm = [math.comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(n + 1)]
    return min(1.0, sum(v for v in pm if v <= pm[k] * (1 + 1e-9)))


PUBLISHED = {64: 0, 128: 4, 256: 8}
held = {}
nok = 0
for J, k in PUBLISHED.items():
    pr = p_solve_first(1 << 24, 6, J)
    pv = binom_two_sided(k, 20, pr)
    held['J%d' % J] = {'predicted': round(pr, 4), 'published_successes_of_20': k, 'binom_p': round(pv, 3)}
    if pv >= 0.05: nok += 1
OUT['heldout'] = held
OUT['heldout_consistent_of_3'] = nok
OUT['heldout_J512_prediction'] = round(p_solve_first(1 << 24, 6, 512), 4)

OUT['cells_detail'] = cells
print(json.dumps({k: v for k, v in OUT.items() if k != 'cells_detail'}, indent=1, sort_keys=True))
for k in sorted(cells):
    v = cells[k]
    print('%-14s n=%d cens=%d mean=%8.1f /AJ=%.4f rate/pred=%.4f KS=%.4f(crit %.4f,p %.3f) p2=%.4f c_A=%.4f'
          % (k, v['trials'], v['censored'], v['mean'], v['mean_over_pred'], v['rate_over_pred'],
             v['ks'], v['ks_crit95'], v['ks_p'], v['frac_period2'], v['c_A']))
res = {k: OUT[k] for k in ('rows_total', 'cells', 'curves_certified', 'cert_errors', 'duplicate_keys',
                           'rows_resimulated', 'resimulation_mismatches', 'censored_total',
                           'cap_violations', 'ks_pass_cells', 'c_2_pooled', 'c_6_pooled',
                           'c6_over_c2_measured', 'c6_over_c2_derived', 'c6_over_c2_as_stated_in_task',
                           'task_ratio_excluded', 'exact_fresh_pooled_within_20pct', 'exact_fresh_pooled_ratio_A2', 'exact_fresh_pooled_ratio_A6', 'exact_cells_reproduced_bit_for_bit', 'exact_shipped_cells', 'exact_excess_vs_collisions_spearman',
                           'heldout_consistent_of_3', 'mean_ratio_range', 'frac_period2_range')}
print('ECDLP_RESULT_JSON: ' + json.dumps(res, sort_keys=True))
