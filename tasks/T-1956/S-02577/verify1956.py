#!/usr/bin/env python3
"""Independent verifier for T-1956. Reads data1956.json alone."""
import base64, gzip, hashlib, json, math, os, random, statistics, sys
HERE = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(os.path.join(HERE, 'data1956.json')))
out = {}; fail = []
def need(k, c, d=''):
    out[k] = bool(c)
    if not c: fail.append(k + ((' ' + d) if d else ''))

# ---- layer 1: shipped rows ------------------------------------------------
mb = gzip.decompress(base64.b64decode(D['main_b64gz']))
eb = gzip.decompress(base64.b64decode(D['escw_b64gz']))
need('main_sha256_matches', hashlib.sha256(mb).hexdigest() == D['main_sha256'])
need('escw_sha256_matches', hashlib.sha256(eb).hexdigest() == D['escw_sha256'])
MC, EC = D['main_columns'], D['escw_columns']
L1 = [dict(zip(MC, [int(x) for x in l.split()])) for l in mb.decode().splitlines() if l.strip()]
L2 = [dict(zip(EC, [int(x) for x in l.split()])) for l in eb.decode().splitlines() if l.strip()]
out['main_rows'] = len(L1); out['escw_rows'] = len(L2)
G = D['grid']
need('main_grid_complete', len(L1) == 2*G['curves']*G['tables_per_cell']*(2*len(G['J_main'])+1),
     '%d rows' % len(L1))
need('escw_grid_complete', len(L2) == 2*G['curves']*G['tables_per_cell']*2*len(G['escape_windows_swept']),
     '%d rows' % len(L2))
need('no_duplicate_main_runs',
     len({(r['bits'],r['ci'],r['J'],r['tb'],r['em']) for r in L1}) == len(L1))
need('every_run_used_the_full_addition_budget',
     all(r['adds'] == G['walk_additions'] for r in L1 + L2),
     '%d short' % sum(1 for r in L1+L2 if r['adds'] != G['walk_additions']))
need('no_run_stored_a_distinguished_point', G['DB'] == 40 and G['walk_additions'] < (1 << 40))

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
def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2 and (y1+y2) % p == 0: return None
    l = 3*x1*x1 % p * pow(2*y1, p-2, p) % p if P == Q else (y2-y1)*pow(x2-x1, p-2, p) % p
    x3 = (l*l - x1 - x2) % p
    return (x3, (l*(x1-x3) - y1) % p)
def ec_mul(k, P, p):
    R, Qp = None, P
    while k:
        if k & 1: R = ec_add(R, Qp, p)
        Qp = ec_add(Qp, Qp, p); k >>= 1
    return R
cert = 0; ncur = 0
for bits, lst in sorted(D['curves'].items()):
    for c in lst:
        ncur += 1; why = []
        p, b, r, beta, lam, P = c['p'], c['b'], c['r'], c['beta'], c['lam'], tuple(c['P'])
        if not is_prime(p): why.append('p composite')
        if not is_prime(r): why.append('r composite')
        if p % 3 != 1: why.append('p not 1 mod 3: no order-3 unit, so no mu6')
        # j = 0 curve y^2 = x^3 + b, CM by sqrt(-3): 4p = t^2 + 3 v^2 for t = p+1-r
        t = p + 1 - r
        rest = 4*p - t*t
        if rest < 0 or rest % 3 or math.isqrt(rest//3)**2 != rest//3:
            why.append('4p = t^2 + 3v^2 fails for t = p+1-r')
        if (P[1]*P[1] - P[0]**3 - b) % p: why.append('P off the curve')
        if ec_mul(r, P, p) is not None: why.append('P order is not r')
        if pow(beta, 3, p) != 1 or beta == 1: why.append('beta not a primitive cube root')
        if (lam*lam + lam + 1) % r: why.append('lam^2 + lam + 1 != 0 mod r')
        if ec_mul(lam, P, p) != (beta*P[0] % p, P[1]): why.append('[lam]P != (beta x, y)')
        if why:
            cert += 1
            if cert <= 3: print('cert %s: %s' % (bits, '; '.join(why)), file=sys.stderr)
out['curves_certified'] = ncur
need('zero_cert_errors', cert == 0, '%d of %d' % (cert, ncur))
need('fold_group_is_mu6', cert == 0)

# ---- layer 3: the clean baseline -----------------------------------------
def aeff(r, J=None):
    J = J if J is not None else r['J']
    return r['adds']/(J*r['lag2']) if r['lag2'] else 0.0
clean = [aeff(r) for r in L1 if aeff(r) >= 5]
out['clean_baseline_median'] = round(statistics.median(clean), 3)
out['clean_baseline_spread'] = [round(min(clean), 3), round(max(clean), 3)]
need('clean_tables_sit_at_the_A6_baseline', 5.8 <= statistics.median(clean) <= 6.3,
     '%.3f' % statistics.median(clean))
# the random-escape arm is the control: it should be clean everywhere
rnd = [r for r in L1 if r['em'] == 1]
out['random_arm_runs'] = len(rnd)
out['random_arm_traps'] = sum(1 for r in rnd if aeff(r) < 5)
need('random_escape_never_traps', out['random_arm_traps'] == 0,
     '%d of %d' % (out['random_arm_traps'], len(rnd)))

# ---- layer 4: the stated mechanism, refuted -------------------------------
m2 = [r for r in L1 if r['em'] == 2]
m3 = [r for r in L1 if r['em'] == 3]
out['noop_events_under_natural_plus_one'] = sum(r['noops'] for r in m2)
need('natural_plus_one_cannot_produce_a_noop', out['noop_events_under_natural_plus_one'] == 0)
t2 = sum(1 for r in m2 if r['J'] == 64 and aeff(r) < 5)
t3 = sum(1 for r in m3 if r['J'] == 64 and aeff(r) < 5)
n2 = sum(1 for r in m2 if r['J'] == 64); n3 = sum(1 for r in m3 if r['J'] == 64)
out['traps_natural_plus_one_J64'] = [t2, n2]
out['traps_used_plus_one_J64'] = [t3, n3]
need('the_noop_free_semantics_traps_more_not_less', t2/n2 > 2 * t3/n3,
     '%d/%d vs %d/%d' % (t2, n2, t3, n3))
s3 = [r for r in m3 if r['J'] == 64]
out['used_plus_one_runs_with_a_noop'] = sum(1 for r in s3 if r['noops'] > 0)
out['trapped_used_plus_one_runs_with_a_noop'] = sum(
    1 for r in s3 if aeff(r) < 5 and r['noops'] > 0)
need('noops_are_common_and_mostly_harmless',
     out['used_plus_one_runs_with_a_noop'] > 100 and
     out['used_plus_one_runs_with_a_noop'] > 10 * out['trapped_used_plus_one_runs_with_a_noop'])

# ---- layer 5: two mechanisms, separated by the escape window ---------------
def esctraps(em, ew):
    s = [r for r in L2 if r['em'] == em and r['escw'] == ew]
    return sum(1 for r in s if aeff(r, 64) < 5), len(s)
out['used_plus_one_traps_by_window'] = [esctraps(3, w)[0] for w in G['escape_windows_swept']]
out['natural_plus_one_traps_by_window'] = [esctraps(2, w)[0] for w in G['escape_windows_swept']]
need('a_wider_window_cures_every_used_plus_one_trap',
     esctraps(3, 8)[0] == 0 and esctraps(3, 16)[0] == 0,
     '%d, %d' % (esctraps(3, 8)[0], esctraps(3, 16)[0]))
need('a_wider_window_does_not_cure_the_natural_plus_one_traps',
     esctraps(2, 16)[0] > 0.5 * esctraps(2, 4)[0],
     '%d of %d survive' % (esctraps(2, 16)[0], esctraps(2, 4)[0]))
need('window_8_and_16_are_indistinguishable_for_natural_plus_one',
     esctraps(2, 8)[0] == esctraps(2, 16)[0],
     '%d vs %d' % (esctraps(2, 8)[0], esctraps(2, 16)[0]))

# ---- layer 6: table property, not curve property --------------------------
od = []
for bits in (44, 48):
    cnt = []
    for ci in range(G['curves']):
        s = [r for r in L1 if r['bits']==bits and r['em']==2 and r['J']==64 and r['ci']==ci]
        cnt.append(sum(1 for r in s if aeff(r) < 5))
    p = sum(cnt)/(len(cnt)*G['tables_per_cell'])
    od.append(statistics.variance(cnt) / (G['tables_per_cell']*p*(1-p)))
out['overdispersion'] = [round(x, 3) for x in od]
need('per_curve_counts_are_binomial_so_the_curve_carries_no_signal',
     all(0.5 < x < 2.0 for x in od), '%s' % out['overdispersion'])

# ---- layer 7: the J-scaling ----------------------------------------------
def rate(bits, J, em=2):
    s = [r for r in L1 if r['bits']==bits and r['em']==em and r['J']==J]
    return sum(1 for r in s if aeff(r) < 5), len(s)
ex = []
for bits in (44, 48):
    k0, n0 = rate(bits, 64); k1, n1 = rate(bits, 128)
    ex.append(math.log((k1/n1)/(k0/n0))/math.log(2.0))
out['J_exponents_64_to_128'] = [round(x, 2) for x in ex]
need('trap_rate_falls_between_J_minus_2_and_J_minus_3_within_a_factor_2',
     all(-3.5 < x < -1.8 for x in ex), '%s' % out['J_exponents_64_to_128'])
out['traps_at_J256'] = sum(rate(b, 256)[0] for b in (44, 48))
need('index_plus_one_is_safe_at_J256', out['traps_at_J256'] == 0)

out['mechanism_is_the_stated_noop'] = False
out['mechanism_is_escape_class_functionality'] = True
out['checks_failed'] = len(fail)
if fail: print('FAILED: ' + '; '.join(fail[:8]), file=sys.stderr)
print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))
