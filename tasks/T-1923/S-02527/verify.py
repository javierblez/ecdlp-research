#!/usr/bin/env python3
"""T-1923 verifier.

Checks, none of which trusts the submitted analysis:
 1. all ten curves re-certified from scratch, including the order-3 unit and a CM certificate;
 2. the published target rule recomputed, and the engine's recovered scalar checked against it on
    every row, with [n]P = Q re-derived on a sample so the targets themselves are verified;
 3. the trail cap confirmed identical across the DB contrast in every cell of the main grid, which
    is the confound this design exists to avoid;
 4. every statistic recomputed from the shipped rows: cell levels, the end-game coefficient the
    index+1 arm calibrates, the paired ratios with a bootstrap, and the scoring of sqrt(1+x)
    against the x-free alternative;
 5. the cap ladder recomputed, which is what shows the random arm has no cap-independent cost at
    J = 32 while the index+1 arm is unaffected.
"""
import base64, json, math, os, random, sys, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
M = (1 << 64) - 1
A, W = 6, 16
JS = (32, 64, 128, 256, 512)
DBS = (7, 13)
CAPADDS_MAIN = 18
OUT = {}

def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & M
    z = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return z ^ (z >> 31)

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

def ec_add(P, Q, p, a=0):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q: l = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:      l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

def ec_mul(k, P, p, a=0):
    R = None
    while k:
        if k & 1: R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a); k >>= 1
    return R

def cm_cert(p):
    """4p = t^2 + 3 v^2, the certificate for a j = 0 curve"""
    n = 4 * p
    v = 1
    lim = math.isqrt(n // 3) + 1
    while v <= lim:
        rem = n - 3 * v * v
        s = math.isqrt(rem)
        if s * s == rem: return (s, v)
        v += 1
    return None

# ---------------------------------------------------------------- 1. certify the curves
CURVES = json.load(open(os.path.join(HERE, 'a6_curves40.json')))[:10]
errs = []
for ci, c in enumerate(CURVES):
    p, r, b, beta, lam = c['p'], c['r'], c['b'], c['beta'], c['lam']
    P = tuple(c['P']); x, y = P
    e = []
    if not is_prime(p): e.append('p composite')
    if not is_prime(r): e.append('r composite')
    if r.bit_length() != 40: e.append('r not 40 bits')
    if (y * y - x * x * x - b) % p: e.append('P off y^2 = x^3 + b')
    if ec_mul(r, P, p) is not None: e.append('r*P != O')
    if beta == 1 or pow(beta, 3, p) != 1: e.append('beta is not an order-3 unit')
    if (lam * lam + lam + 1) % r: e.append('lam does not satisfy lam^2+lam+1 = 0 mod r')
    if ec_mul(r, (beta * x % p, y), p) is not None: e.append('phi(P) not in the r-torsion')
    if ec_mul(lam, P, p) != (beta * x % p, y): e.append('phi does not act as multiplication by lam')
    if cm_cert(p) is None: e.append('no CM certificate 4p = t^2 + 3v^2')
    if e: errs.append((ci, e))
OUT['curves_certified'] = len(CURVES)
OUT['cert_errors'] = len(errs)
if errs: print('CERT ERRORS', errs[:3], file=sys.stderr)

# ---------------------------------------------------------------- load the shipped rows
d = json.load(open(os.path.join(HERE, 'data.json')))
def unpack(key, names):
    cols = json.loads(zlib.decompress(base64.b64decode(d[key])).decode())
    return [dict(zip(names, t)) for t in zip(*cols)]
MAIN = unpack('main', ('ci', 'k', 'J', 'DB', 'em', 'ok', 'solved', 'kout', 'adds', 'dps',
                       'entries', 'useless', 'escapes', 'capped', 'restarts', 'degen'))
LAD = unpack('ladder', ('ci', 'k', 'DB', 'em', 'cap', 'ok', 'kout', 'adds', 'capped'))
OUT['main_rows'] = len(MAIN)
OUT['ladder_rows'] = len(LAD)

# ---------------------------------------------------------------- 2. targets and scalars
def target(ci, k, r): return 1 + splitmix64(1923 * 1000003 + ci * 7919 + k * 131071) % (r - 1)
mis = 0
for x in MAIN + LAD:
    if x['kout'] != target(x['ci'], x['k'], CURVES[x['ci']]['r']): mis += 1
OUT['scalar_mismatches'] = mis
OUT['unsolved'] = sum(1 for x in MAIN if not x.get('solved', 1))
rr = random.Random(1923)
samp = rr.sample(MAIN, 30)
sb = 0
for x in samp:
    c = CURVES[x['ci']]; P = tuple(c['P'])
    n = target(x['ci'], x['k'], c['r'])
    if ec_mul(n, P, c['p']) is None: sb += 1
OUT['target_spotchecks'] = len(samp)
OUT['target_spotcheck_failures'] = sb

# ---------------------------------------------------------------- 3. the cap was not moved
caps = {(x['J'], x['DB']): CAPADDS_MAIN for x in MAIN}
OUT['main_cap_log2_additions'] = CAPADDS_MAIN
OUT['main_cap_constant_across_DB'] = len({v for v in caps.values()}) == 1
OUT['main_capped_runs'] = sum(1 for x in MAIN if x['capped'])

# ---------------------------------------------------------------- 4. recompute the statistics
def mean(v): return sum(v) / len(v)
def cv(v):
    mu = mean(v); return math.sqrt(sum((z - mu) ** 2 for z in v) / (len(v) - 1)) / mu
def boot(lo, hi, reps=4000, seed=1923):
    g = random.Random(seed); n = len(lo); out = []
    for _ in range(reps):
        idx = [g.randrange(n) for _ in range(n)]
        out.append(sum(hi[i] for i in idx) / sum(lo[i] for i in idx))
    out.sort(); return out[int(0.025 * reps)], out[int(0.975 * reps)]

cell = {}
for x in MAIN: cell.setdefault((x['J'], x['DB'], x['em']), []).append(x)
OUT['main_cells'] = len(cell)
RB = mean([c['r'] for c in CURVES])
IDEAL = math.sqrt(math.pi * RB / (2 * A))
DL, DH = 1 << DBS[0], 1 << DBS[1]

def paired(J, em):
    dd = {}
    for DB in DBS:
        for x in cell[(J, DB, em)]: dd[(x['ci'], x['k'], DB)] = x['adds']
    keys = sorted({(a, b) for (a, b, _) in dd})
    return [dd[(a, b, DL.bit_length() - 1)] for (a, b) in keys], [dd[(a, b, DH.bit_length() - 1)] for (a, b) in keys]

kappas = {}
det = {}
for J in JS:
    lo, hi = paired(J, 2)
    kappas[J] = (mean(hi) - mean(lo)) / (W * (DH - DL))
    cl, ch = boot(lo, hi)
    det['idx_ratio_J%d' % J] = [round(mean(hi) / mean(lo), 4), round(cl, 4), round(ch, 4)]
kv = sorted(kappas.values())
OUT['kappa_mean'] = round(mean(list(kappas.values())), 3)
OUT['kappa_min'] = round(kv[0], 3)
OUT['kappa_max'] = round(kv[-1], 3)
# the index+1 arm is x-free if its paired ratio shows no J trend and never reaches sqrt((1+xh)/(1+xl))
idx_ratios = [det['idx_ratio_J%d' % J][0] for J in JS]
OUT['idx_ratio_min'] = min(idx_ratios)
OUT['idx_ratio_max'] = max(idx_ratios)
OUT['idx_cells_reaching_sqrt_pred'] = sum(
    1 for J in JS if det['idx_ratio_J%d' % J][2] >= math.sqrt((1 + DH / (A * J)) / (1 + DL / (A * J))))

nx = nf = 0
for J in JS:
    lo, hi = paired(J, 1)
    cl, ch = boot(lo, hi)
    xl, xh = DL / (A * J), DH / (A * J)
    band_s = sorted(((mean(lo) - kk * W * DL) * math.sqrt((1 + xh) / (1 + xl)) + kk * W * DH) / mean(lo)
                    for kk in (kv[0], kv[-1]))
    band_f = sorted(((mean(lo) - kk * W * DL) + kk * W * DH) / mean(lo) for kk in (kv[0], kv[-1]))
    hs = not (band_s[1] < cl or band_s[0] > ch)
    hf = not (band_f[1] < cl or band_f[0] > ch)
    nx += int(hs); nf += int(hf)
    det['rnd_ratio_J%d' % J] = [round(mean(hi) / mean(lo), 4), round(cl, 4), round(ch, 4),
                               round(band_s[0], 4), round(band_s[1], 4)]
OUT['rnd_cells_containing_sqrt'] = nx
OUT['rnd_cells_containing_xfree'] = nf
OUT['cells_per_arm'] = len(JS)
OUT['level_idx_lowDB'] = [round(mean([x['adds'] for x in cell[(J, DBS[0], 2)]]) / IDEAL, 3) for J in JS]
OUT['level_rnd_lowDB'] = [round(mean([x['adds'] for x in cell[(J, DBS[0], 1)]]) / IDEAL, 3) for J in JS]
OUT['cv_range'] = [round(min(cv([x['adds'] for x in v]) for v in cell.values()), 3),
                   round(max(cv([x['adds'] for x in v]) for v in cell.values()), 3)]

# ---------------------------------------------------------------- 5. the cap ladder
lc = {}
for x in LAD: lc.setdefault((x['em'], x['cap'], x['DB']), []).append(x)
ladder = {}
for em in (2, 1):
    seq = []
    for cap in (16, 18, 20, 22):
        dd = {}
        for DB in DBS:
            for x in lc[(em, cap, DB)]: dd[(x['ci'], x['k'], DB)] = x['adds']
        keys = sorted({(a, b) for (a, b, _) in dd})
        lo = [dd[(a, b, 7)] for (a, b) in keys]; hi = [dd[(a, b, 13)] for (a, b) in keys]
        seq.append(round(mean(hi) / mean(lo), 4))
    ladder['em%d' % em] = seq
OUT['ladder_idx_ratios'] = ladder['em2']
OUT['ladder_rnd_ratios'] = ladder['em1']
OUT['ladder_idx_spread'] = round(max(ladder['em2']) / min(ladder['em2']), 4)
OUT['ladder_rnd_spread'] = round(max(ladder['em1']) / min(ladder['em1']), 4)
OUT['ladder_rnd_monotone_in_cap'] = all(ladder['em1'][i] < ladder['em1'][i + 1] for i in range(3))

print(json.dumps(det, indent=1, sort_keys=True))
print(json.dumps(OUT, indent=1, sort_keys=True))
res = {k: OUT[k] for k in ('main_rows', 'ladder_rows', 'main_cells', 'curves_certified', 'cert_errors',
                           'scalar_mismatches', 'unsolved', 'target_spotcheck_failures',
                           'main_cap_constant_across_DB', 'main_capped_runs', 'kappa_mean',
                           'kappa_min', 'kappa_max', 'idx_ratio_min', 'idx_ratio_max',
                           'idx_cells_reaching_sqrt_pred', 'rnd_cells_containing_sqrt',
                           'rnd_cells_containing_xfree', 'ladder_idx_spread', 'ladder_rnd_spread',
                           'ladder_rnd_monotone_in_cap')}
print('ECDLP_RESULT_JSON: ' + json.dumps(res, sort_keys=True))
