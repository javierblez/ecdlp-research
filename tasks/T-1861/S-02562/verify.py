"""T-1861 verifier (Python 3 stdlib only, no third-party code).

Reads results1861.json (packed per-curve aggregates, curve certificates, and
sample verified solve rows), certifies all curves, re-enumerates the exact
indecomposable-pairing counts N_k and predictions c_k, recomputes c_k ratios,
Poisson and curve-cluster bootstrap CIs and the three log-ratio scaling fits
from the packed rows, checks samples by independent affine EC scalar
multiplication, and compares every recomputed quantity with
results_summary.json.  Prints one compact JSON object on the final stdout line.
"""
import json, math, os, random, sys, time

BASE = os.path.dirname(os.path.abspath(__file__))

def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def pt_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def pt_mul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = pt_add(R, Q, p)
        Q = pt_add(Q, Q, p)
        k >>= 1
    return R

def all_matchings(items):
    if not items:
        yield []
        return
    a = items[0]
    for idx in range(1, len(items)):
        b = items[idx]
        rest = items[1:idx] + items[idx + 1:]
        for m in all_matchings(rest):
            yield [(a, b)] + m

def indecomposable(m, n):
    mate = {}
    for a, b in m:
        mate[a] = b; mate[b] = a
    for length in range(2, n, 2):
        for start in range(0, n - length + 1):
            end = start + length - 1
            if all(start <= mate[x] <= end for x in range(start, end + 1)):
                return False
    return True

def pairing_counts():
    out = []
    for k in range(1, 7):
        n = 2 * k
        out.append(sum(1 for m in all_matchings(list(range(n))) if indecomposable(m, n)))
    return out

def pois_cdf(k, lam):
    if lam <= 0: return 1.0
    if k < 0: return 0.0
    s = 0.0; term = math.exp(-lam)
    for i in range(k + 1):
        if i > 0: term *= lam / i
        s += term
    return min(1.0, s)

def pois_ci(d, alpha=0.05):
    if d == 0:
        return 0.0, -math.log(alpha / 2.0)
    if d < 1000:
        lo_l, lo_h = 0.0, d + 10 * math.sqrt(d) + 30
        for _ in range(80):
            mid = 0.5 * (lo_l + lo_h)
            if 1.0 - pois_cdf(d - 1, mid) < alpha / 2.0: lo_l = mid
            else: lo_h = mid
        lo = 0.5 * (lo_l + lo_h)
        hi_l, hi_h = 0.0, d + 10 * math.sqrt(d) + 30
        for _ in range(80):
            mid = 0.5 * (hi_l + hi_h)
            if pois_cdf(d, mid) > alpha / 2.0: hi_l = mid
            else: hi_h = mid
        hi = 0.5 * (hi_l + hi_h)
        return lo, hi
    z = 1.959963984540054
    def chi2_q(df, zz):
        h = 2.0 / (9.0 * df)
        return df * (1.0 - h + zz * math.sqrt(h)) ** 3
    lo = 0.5 * chi2_q(2.0 * d, -z)
    hi = 0.5 * chi2_q(2.0 * d + 2.0, z)
    return lo, hi

def gammaincc_reg(a, x):
    if x <= 0: return 1.0
    if x < a + 1.0:
        ap = a; summ = 1.0 / a; delta = summ
        for _ in range(200):
            ap += 1.0; delta *= x / ap; summ += delta
            if abs(delta) < abs(summ) * 1e-14: break
        p = summ * math.exp(-x + a * math.log(x) - math.lgamma(a))
        return max(0.0, 1.0 - p)
    b = x + 1.0 - a; c = 1e300; d = 1.0 / b; h = d
    for i in range(1, 201):
        an = -i * (i - a); b += 2.0
        d = an * d + b
        if abs(d) < 1e-300: d = 1e-300
        c = b + an / c
        if abs(c) < 1e-300: c = 1e-300
        d = 1.0 / d; delt = d * c; h *= delt
        if abs(delt - 1.0) < 1e-14: break
    return math.exp(-x + a * math.log(x) - math.lgamma(a)) * h

def chi2_sf(x, dof):
    return gammaincc_reg(dof / 2.0, x / 2.0)

def main():
    t0 = time.time()
    R = json.load(open(os.path.join(BASE, 'results1861.json'), encoding='utf-8'))
    S = json.load(open(os.path.join(BASE, 'results_summary.json'), encoding='utf-8'))
    J = R['J']; W = R['W']; DB = R['DB']
    assert J == 16 and W == 16 and DB == 8

    # 1. certify all curves from parameters
    cert_errors = 0
    curves_by_id = {}
    for c in R['curves']:
        p, b, r, cc = c['p'], c['b'], c['r'], c['c']
        P = tuple(c['P'])
        ok = (p == (1 << 40) - cc and p % 3 == 2 and (p + 1) == 6 * r and
              is_prime(p) and is_prime(r) and b % p != 0 and
              (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0 and
              pt_mul(r, P, p) is None)
        if not ok:
            cert_errors += 1
        curves_by_id[c['id']] = c
    certified = len(R['curves']) - cert_errors

    # 2. totals and per-curve packed validation
    aggs = R['aggregates']
    tot_ev = [0] * 7; tot_el = [0] * 7
    attempted = verified = censored = fails = 0
    normal_add = total_add = 0
    for a in aggs:
        assert 0 <= a['curve'] < len(R['curves'])
        assert a['attempted'] >= a['verified'] + a['censored']
        attempted += a['attempted']; verified += a['verified']
        censored += a['censored']; fails += a['fails']
        normal_add += a['normal_additions']; total_add += a['total_additions']
        for k in range(1, 7):
            L = 2 * k
            tot_ev[k] += a['events'][L]; tot_el[k] += a['eligible'][L]
            assert a['events'][L] >= 0 and a['eligible'][L] >= a['events'][L]
        for L in (3, 5, 7, 9, 11):
            assert a['events'][L] <= 100, 'unexpectedly many odd-lag events'
    assert len(aggs) == 10
    assert verified >= 10000 and verified == R['total_verified']
    assert attempted == R['total_attempted'] and attempted == 10 * R['sessions_per_curve']
    assert censored == R['total_censored'] and fails == R['total_fails']
    assert normal_add == R['total_normal_additions'] and total_add == R['total_additions']

    # 3. exact pairing predictions
    Nk = pairing_counts()
    assert Nk == [1, 1, 4, 27, 248, 2830]
    pred = [Nk[k] / (2 ** k) for k in range(6)]
    assert pred == [1.0, 0.5, 1.0, 3.375, 15.5, 88.4375]

    # 4. c_k, Poisson CIs, ratios
    rows = []
    for k in range(1, 7):
        E = tot_ev[k]; Den = tot_el[k]
        assert E > 0 and Den > 0
        elo, ehi = pois_ci(E)
        scale = 2.0 * (J ** k) / Den
        c = scale * E
        rows.append({'k': k, 'events': E, 'eligible': Den, 'c': c, 'c_lo': scale * elo, 'c_hi': scale * ehi,
                     'ratio': c / pred[k - 1], 'ratio_lo': scale * elo / pred[k - 1], 'ratio_hi': scale * ehi / pred[k - 1],
                     'poisson_rel_err': 1.0 / math.sqrt(E)})

    # 5. curve-cluster bootstrap
    Bn = 5000; rng = random.Random(1861001)
    boot_vals = [[] for _ in range(6)]
    ncur = len(aggs)
    for _ in range(Bn):
        idxs = [rng.randrange(ncur) for _ in range(ncur)]
        for k in range(6):
            ev = sum(aggs[i]['events'][2 * (k + 1)] for i in idxs)
            el = sum(aggs[i]['eligible'][2 * (k + 1)] for i in idxs)
            boot_vals[k].append(2.0 * (J ** (k + 1)) * ev / el)
    cluster_ci = []
    for k in range(6):
        v = sorted(boot_vals[k])
        cluster_ci.append((v[int(0.025 * Bn)], v[int(0.975 * Bn) - 1]))

    # 6. J=32 reference and scaling fits
    E32 = S['S02401_J32']['events']; D32 = S['S02401_J32']['eligible']
    c32 = [2.0 * (32 ** k) * E32[k - 1] / D32[k - 1] for k in range(1, 7)]
    R32 = [c32[i] / pred[i] for i in range(6)]
    dInvJ = 1.0 / 16.0 - 1.0 / 32.0
    y = []; vars_ = []
    for k in range(1, 7):
        c16 = rows[k - 1]['c']
        y.append(math.log(c16 / c32[k - 1]))
        vars_.append(1.0 / rows[k - 1]['events'] + 1.0 / E32[k - 1])
    fits = {}
    for name, xs in [('1/J', [dInvJ] * 6), ('k/J', [k * dInvJ for k in range(1, 7)]), ('k^2/J', [k * k * dInvJ for k in range(1, 7)])]:
        beta = sum(x * yy / v for x, yy, v in zip(xs, y, vars_)) / sum(x * x / v for x, v in zip(xs, vars_))
        chi2 = sum((yy - beta * x) ** 2 / v for x, yy, v in zip(xs, y, vars_))
        fits[name] = {'beta': beta, 'chi2': chi2, 'dof': 5, 'p': chi2_sf(chi2, 5)}
    chi2_dbl = 0.0
    for k in range(1, 7):
        R16m = rows[k - 1]['ratio']; pred16 = max(-1.0, 2.0 * R32[k - 1] - 1.0)
        var = R16m * R16m / rows[k - 1]['events'] + 4.0 * R32[k - 1] ** 2 / E32[k - 1]
        chi2_dbl += (R16m - pred16) ** 2 / var

    # 7. compare recomputed values with shipped results_summary.json
    mism = 0
    if certified != S.get('curves_certified'): mism += 1
    if verified != S.get('verified_solves'): mism += 1
    if censored != S.get('censored_sessions'): mism += 1
    if fails != S.get('failed_sessions'): mism += 1
    if tot_ev[6] != S.get('lag12_events'): mism += 1
    if Nk != S.get('N_pairings'): mism += 1
    for i, r in enumerate(rows):
        sr = S['rows'][i]
        for key in ('events', 'eligible'):
            if r[key] != sr[key]: mism += 1
        for key in ('c', 'c_lo', 'c_hi', 'ratio', 'ratio_lo', 'ratio_hi'):
            if abs(r[key] - sr[key]) > 1e-10 * max(1.0, abs(r[key])): mism += 1
        cl = S['cluster_ci']['c'][i]
        if abs(cluster_ci[i][0] - cl[0]) > 1e-10 * max(1.0, abs(cl[0])) or abs(cluster_ci[i][1] - cl[1]) > 1e-10 * max(1.0, abs(cl[1])): mism += 1
    for name in ('1/J', 'k/J', 'k^2/J'):
        f = fits[name]; sf = S['scaling_fits'][name]
        for key in ('beta', 'chi2', 'p'):
            if abs(f[key] - sf[key]) > 1e-8 * max(1.0, abs(sf[key])): mism += 1
    if abs(chi2_dbl - S['deficit_doubling_chi2']) > 1e-8 * max(1.0, abs(chi2_dbl)): mism += 1

    # 8. sample rows: independent [k]P == [planted]P on-curve checks
    samples = R.get('samples', [])
    sample_ok = 0; sample_bad = 0
    for s in samples:
        c = curves_by_id[s['curve']]
        p = c['p']; b = c['b']; P = tuple(c['P'])
        if not (s['verified'] == 1 and s['planted'] == s['recovered'] and s['normal_additions'] > 0):
            sample_bad += 1; continue
        if not (1 <= s['planted'] < c['r']):
            sample_bad += 1; continue
        Q = pt_mul(s['planted'], P, p)
        K = pt_mul(s['recovered'], P, p)
        if Q is not None and Q == K and (Q[1] * Q[1] - (Q[0] ** 3 + b)) % p == 0:
            sample_ok += 1
        else:
            sample_bad += 1
    if sample_ok != S.get('samples_checked') or sample_bad != 0: mism += 1

    res = {
        'ok': cert_errors == 0 and mism == 0 and sample_bad == 0,
        'curves_certified': certified,
        'cert_errors': cert_errors,
        'verified_solves': verified,
        'censored_sessions': censored,
        'failed_sessions': fails,
        'lag12_events': tot_ev[6],
        'odd_lag_events_total': sum(a['events'][L] for a in aggs for L in (3, 5, 7, 9, 11)),
        'N_pairings_match': Nk == [1, 1, 4, 27, 248, 2830],
        'samples_checked': sample_ok,
        'sample_bad': sample_bad,
        'summary_mismatches': mism,
    }
    print('verify elapsed %.2fs' % (time.time() - t0), file=sys.stderr)
    print(json.dumps(res, separators=(',', ':'), sort_keys=True))

if __name__ == '__main__':
    main()
