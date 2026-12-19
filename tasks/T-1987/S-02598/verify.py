"""T-1987 verifier (Python stdlib + local foldwalk reference)."""
import base64, json, math, os, random, struct, sys, time, zlib
from collections import Counter

BASE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE)
import foldwalk as fw

BITS = [40, 42, 44]
MULS = [50, 100, 200, 400]
A = 6; J = 256; W = 8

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
    return (x3, (lam * (x1 - x3) - y1) % p)

def pt_mul(k, P, p):
    R = None
    while k:
        if k & 1: R = pt_add(R, P, p)
        P = pt_add(P, P, p); k >>= 1
    return R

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

def chi2_sf(x, dof): return gammaincc_reg(dof / 2.0, x / 2.0)

def deriv_second(groups, b):
    g = 0.0; h = 0.0
    for e, d, n in groups:
        if d:
            x = b * e
            if x <= 50.0:
                em1 = math.expm1(x)
                g += d * e / em1
                h += d * e * e * math.exp(x) / (em1 * em1)
        g -= (n - d) * e
    return g, h

def fit_beta(groups):
    D = sum(d for e, d, n in groups); N = sum(n for e, d, n in groups)
    if D == 0: return 0.0
    mean_e = sum(e * n for e, d, n in groups) / N
    frac = min(D / N, 1 - 1e-9)
    b = -math.log1p(-frac) / mean_e
    if not (b > 0) or not math.isfinite(b): b = 1e-6
    lo = 0.0; hi = None
    for _ in range(80):
        g, h = deriv_second(groups, b)
        if g > 0: lo = b
        else: hi = b
        bn = b + g / h if h > 0 else None
        if bn is None or not math.isfinite(bn) or bn <= lo or (hi is not None and bn >= hi):
            bn = b * 2.0 if hi is None else 0.5 * (lo + hi)
        if abs(bn - b) <= 1e-11 * max(1.0, b):
            b = bn; break
        b = bn
        if hi is None and b > 1e-12:
            g2, _ = deriv_second(groups, b)
            if g2 > 0:
                b *= 2.0
                if b > 1e6: break
    return b

def q90_of(vals):
    if not vals: return 0
    s = sorted(vals)
    return s[min(len(s) - 1, math.ceil(0.9 * len(s)) - 1)]

def pois_cdf_small(k, lam):
    s = 0.0; term = math.exp(-lam)
    for i in range(k + 1):
        if i > 0: term *= lam / i
        s += term
    return s

def pois_upper95(d):
    if d == 0: return -math.log(0.05)
    lo, hi = 0.0, d + 20.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if pois_cdf_small(d, mid) > 0.05: lo = mid
        else: hi = mid
    return 0.5 * (lo + hi)

def ols_slope(xs, ys, ws=None):
    if len(xs) < 2: return None
    if ws is None: ws = [1.0] * len(xs)
    sw = sum(ws); mx = sum(w * x for w, x in zip(ws, xs)) / sw; my = sum(w * y for w, y in zip(ws, ys)) / sw
    den = sum(w * (x - mx) ** 2 for w, x in zip(ws, xs))
    if den <= 0: return None
    return sum(w * (x - mx) * (y - my) for w, x, y in zip(ws, xs, ys)) / den

def pct(vals, p):
    if not vals: return None
    s = sorted(vals)
    return s[int(p * (len(s) - 1))]

def cmp_rec(a, b, path, bad):
    if isinstance(a, dict) and isinstance(b, dict):
        if set(a.keys()) != set(b.keys()):
            bad.append(path + ':keys')
            return
        for k in a: cmp_rec(a[k], b[k], path + '.' + str(k), bad)
    elif isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b): bad.append(path + ':len'); return
        for i, (x, y) in enumerate(zip(a, b)): cmp_rec(x, y, path + '[%d]' % i, bad)
    elif isinstance(a, (int, float)) and isinstance(b, (int, float)) and not isinstance(a, bool) and not isinstance(b, bool):
        if isinstance(a, int) and isinstance(b, int):
            if a != b: bad.append(path + ':%r!=%r' % (a, b))
        else:
            if abs(a - b) > 1e-7 * max(1.0, abs(a), abs(b)): bad.append(path + ':%r!=%r' % (a, b))
    else:
        if a != b: bad.append(path + ':%r!=%r' % (a, b))

def main():
    t0 = time.time()
    curves = json.load(open(os.path.join(BASE, 'curves1987.json'), encoding='utf-8'))
    S = json.load(open(os.path.join(BASE, 'results_summary.json'), encoding='utf-8'))
    # 1. curve certificates
    cert_err = 0
    for c in curves:
        p, b, r, z = c['p'], c['b'], c['r'], c.get('zeta')
        P = (c['P'][0], c['P'][1])
        ok = (c['A'] == 6 and c['kind'] == 'a6' and c['a'] % p == 0 and b % p != 0 and
              is_prime(p) and is_prime(r) and p % 3 == 1 and r % 3 == 1 and
              z is not None and z % p != 1 and pow(z, 3, p) == 1 and
              (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0 and P != (0, 0) and
              pt_mul(r, P, p) is None and p.bit_length() == c['bits'] and
              abs(r - (p + 1)) <= 2 * math.isqrt(p) + 2 and r > (p + 1 + 2 * math.isqrt(p) + 2) / 2)
        # curve order conditional on prime field Hasse: r|#E and 2r > Hasse upper forces #E=r
        if not ok: cert_err += 1
    certified = len(curves) - cert_err
    r_by_bi = {(c['bits'], c['idx']): c['r'] for c in curves}
    curve_by_bi = {(c['bits'], c['idx']): c for c in curves}

    raw_e = zlib.decompress(base64.b64decode(open(os.path.join(BASE, 'rows_escaped.b64'), 'r', encoding='ascii').read()))
    raw_b = zlib.decompress(base64.b64decode(open(os.path.join(BASE, 'rows_baseline.b64'), 'r', encoding='ascii').read()))
    assert len(raw_e) == 7200 * 10 and len(raw_b) == 7200 * 8
    esc = {}; base = {}
    pos_e = pos_b = 0
    for bits in BITS:
        for ci in range(10):
            for rep in range(60):
                for m in MULS:
                    cap = m * A * J
                    a, period, escapes = struct.unpack_from('<IIH', raw_e, pos_e); pos_e += 10
                    died = a & 1; ds = a >> 1
                    steps = ds if died else cap
                    assert 0 <= steps <= cap
                    esc[(bits, ci, rep, cap)] = {'died': died, 'death_step': ds, 'period': period, 'escapes': escapes, 'steps': steps}
                    a2, period2 = struct.unpack_from('<II', raw_b, pos_b); pos_b += 8
                    died2 = a2 & 1; ds2 = a2 >> 1
                    steps2 = ds2 if died2 else cap
                    assert 0 <= steps2 <= cap
                    base[(bits, ci, rep, cap)] = {'died': died2, 'death_step': ds2, 'period': period2, 'escapes': 0, 'steps': steps2}

    # 2. baseline stats
    base_stats = {}
    for bits in BITS:
        for m in MULS:
            cap = m * A * J
            cell = [base[(bits, ci, rep, cap)] for ci in range(10) for rep in range(60)]
            hist = Counter(r['period'] for r in cell if r['died'])
            cens = sum(1 for r in cell if not r['died'])
            base_stats[('%d/%d' % (bits, m))] = {'trials': 600, 'censored': cens, 'period_hist': {str(k): v for k, v in sorted(hist.items())},
                                                'P_gt_8': (sum(v for k, v in hist.items() if k > 8) / (600 - cens)) if 600 - cens else None}

    # 3. escaped cells
    cells = {}; cell_list = []
    for bits in BITS:
        for m in MULS:
            cap = m * A * J
            cell = [esc[(bits, ci, rep, cap)] for ci in range(10) for rep in range(60)]
            deaths = sum(r['died'] for r in cell); periods = [r['period'] for r in cell if r['died']]
            hist = Counter(periods)
            steps = sum(r['steps'] for r in cell); escs = sum(r['escapes'] for r in cell)
            exposure = sum(cap * cap / r_by_bi[(bits, r['ci'])] for r in [])  # placeholder
            exposure = 0.0
            for r in cell:
                pass
            # exposure uses curve idx from ordering; compute explicitly by curve/rep
            exposure = sum(cap * cap / r_by_bi[(bits, ci)] for ci in range(10) for rep in range(60))
            q90 = q90_of(periods)
            d = {'bits': bits, 'm': m, 'cap': cap, 'trials': 600, 'deaths': deaths, 'censored': 600 - deaths,
                 'escapes': escs, 'total_steps': steps, 'total_additions': steps + escs,
                 'period_hist': {str(k): v for k, v in sorted(hist.items())},
                 'deaths_le_8': sum(v for k, v in hist.items() if k <= 8),
                 'max_period': max(periods) if periods else 0, 'min_period_gt_8': min(periods) if periods else 0,
                 'exposure_sum': exposure, 'mean_exposure': exposure / 600.0,
                 'death_fraction': deaths / 600.0, 'q90': q90,
                 'max_over_cap': (max(periods) / cap) if periods else 0.0,
                 'q90_over_cap': (q90 / cap) if periods else 0.0}
            if deaths < 10:
                lam = pois_upper95(deaths)
                d['sparse_lt10_deaths'] = True
                d['poisson_upper95_expected_deaths_in_600'] = lam
                d['poisson_upper95_death_fraction'] = lam / 600.0
                d['raw_q90_and_max_are_descriptive_only'] = True
            else:
                d['sparse_lt10_deaths'] = False
            cells[(bits, m)] = d; cell_list.append(d)

    # 4. beta fits and chi2
    def groups_for(draw):
        gs = []
        for bits in BITS:
            for ci in draw[bits]:
                rr = r_by_bi[(bits, ci)]
                for m in MULS:
                    cap = m * A * J
                    dsum = sum(esc[(bits, ci, rep, cap)]['died'] for rep in range(60))
                    gs.append((cap * cap / rr, dsum, 60))
        return gs
    full_draw = {bits: list(range(10)) for bits in BITS}
    beta = fit_beta(groups_for(full_draw))
    beta_size = {bits: fit_beta(groups_for({bits: list(range(10)), **{bb: [] for bb in BITS if bb != bits}})) for bits in BITS}
    # fix groups_for for single bits: keys with empty lists contribute nothing
    cell_fit = {}; chi2 = 0.0
    for bits in BITS:
        for m in MULS:
            cap = m * A * J
            pred = 0.0; var = 0.0
            for ci in range(10):
                e = cap * cap / r_by_bi[(bits, ci)]
                p = -math.expm1(-beta * e)
                pred += 60 * p; var += 60 * p * (1 - p)
            d = cells[(bits, m)]['deaths']
            resid = (d - pred) / math.sqrt(var) if var > 0 else 0.0
            chi2 += resid * resid
            cell_fit['%d/%d' % (bits, m)] = {'pred_deaths': pred, 'obs_deaths': d, 'observed_deaths': d, 'pearson_resid': resid, 'var': var}
    chi2_p = chi2_sf(chi2, 11)

    # 5. bootstrap
    curve_death = {}; curve_periods = {}
    for bits in BITS:
        for ci in range(10):
            for m in MULS:
                cap = m * A * J
                curve_death[(bits, ci, m)] = sum(esc[(bits, ci, rep, cap)]['died'] for rep in range(60))
                curve_periods[(bits, ci, m)] = [esc[(bits, ci, rep, cap)]['period'] for rep in range(60) if esc[(bits, ci, rep, cap)]['died']]
    B = 2000; rng = random.Random(1987001)
    boot_beta = []; boot_beta_s = {bits: [] for bits in BITS}; slope_frac_boot = []; slope_rate_boot = []; slope_hazard_boot = []
    period_slope_size_boot = {bits: [] for bits in BITS}; period_slope_pool_boot = []
    q90_boot = {}; max_boot = {}
    for bits in BITS:
        for m in MULS:
            q90_boot[(bits, m)] = []; max_boot[(bits, m)] = []
    for _ in range(B):
        draw = {bits: [rng.randrange(10) for _ in range(10)] for bits in BITS}
        gs_all = []
        for bits in BITS:
            gs = []
            for ci in draw[bits]:
                rr = r_by_bi[(bits, ci)]
                for m in MULS:
                    cap = m * A * J
                    gs.append((cap * cap / rr, curve_death[(bits, ci, m)], 60))
            gs_all.extend(gs)
            boot_beta_s[bits].append(fit_beta(gs))
        boot_beta.append(fit_beta(gs_all))
        cell_d = {}; cell_e = {}
        for bits in BITS:
            for m in MULS:
                cap = m * A * J
                dsum = sum(curve_death[(bits, ci, m)] for ci in draw[bits])
                esum = sum(cap * cap / r_by_bi[(bits, ci)] * 60 for ci in draw[bits])
                cell_d[(bits, m)] = dsum; cell_e[(bits, m)] = esum / 600.0
        xs = []; ys = []; ws = []; xr = []; yr = []; xh = []; yh = []
        for key in cell_d:
            d = cell_d[key]; e = cell_e[key]
            if d > 0:
                xs.append(math.log(e)); ys.append(math.log(d / 600.0)); ws.append(d)
                xr.append(math.log(e)); yr.append(math.log(d / (600.0 * e)))
                xh.append(math.log(e)); yh.append(math.log(-math.log1p(-d / 600.0)))
        s1 = ols_slope(xs, ys, ws); s2 = ols_slope(xr, yr, ws); s3 = ols_slope(xh, yh, ws)
        if s1 is not None: slope_frac_boot.append(s1)
        if s2 is not None: slope_rate_boot.append(s2)
        if s3 is not None: slope_hazard_boot.append(s3)
        pooled_x = []; pooled_y = []
        for bits in BITS:
            sx = []; sy = []
            for m in MULS:
                cap = m * A * J
                vals = []
                for ci in draw[bits]: vals.extend(curve_periods[(bits, ci, m)])
                if len(vals) >= 10:
                    q = q90_of(vals)
                    sx.append(math.log(cap)); sy.append(math.log(q))
                    pooled_x.append(math.log(cap)); pooled_y.append(math.log(q))
                    q90_boot[(bits, m)].append(q)
                max_boot[(bits, m)].append(max(vals) if vals else 0)
            sl = ols_slope(sx, sy)
            if sl is not None: period_slope_size_boot[bits].append(sl)
        slp = ols_slope(pooled_x, pooled_y)
        if slp is not None: period_slope_pool_boot.append(slp)
    def obs_slope(which):
        keys = [(b, m) for b in BITS for m in MULS if cells[(b, m)]['deaths'] > 0]
        xs = [math.log(cells[k]['mean_exposure']) for k in keys]; ws = [cells[k]['deaths'] for k in keys]
        if which == 'frac': ys = [math.log(cells[k]['death_fraction']) for k in keys]
        elif which == 'rate': ys = [math.log(cells[k]['deaths'] / (600.0 * cells[k]['mean_exposure'])) for k in keys]
        else: ys = [math.log(-math.log1p(-cells[k]['death_fraction'])) for k in keys]
        return ols_slope(xs, ys, ws)
    boot = {
        'B': B,
        'beta_ci': [pct(boot_beta, 0.025), pct(boot_beta, 0.975)],
        'beta_size_ci': {str(b): [pct(boot_beta_s[b], 0.025), pct(boot_beta_s[b], 0.975)] for b in BITS},
        'slope_death_fraction_vs_exposure': {'slope': obs_slope('frac'), 'ci': [pct(slope_frac_boot, 0.025), pct(slope_frac_boot, 0.975)]},
        'slope_normalized_rate_vs_exposure': {'slope': obs_slope('rate'), 'ci': [pct(slope_rate_boot, 0.025), pct(slope_rate_boot, 0.975)]},
        'slope_hazard_vs_exposure': {'slope': obs_slope('haz'), 'ci': [pct(slope_hazard_boot, 0.025), pct(slope_hazard_boot, 0.975)]},
        'period_slope_size': {str(b): {'slope': ols_slope([math.log(cells[(b, m)]['cap']) for m in MULS if cells[(b, m)]['deaths'] >= 10],
                                                    [math.log(cells[(b, m)]['q90']) for m in MULS if cells[(b, m)]['deaths'] >= 10]),
                                        'ci': [pct(period_slope_size_boot[b], 0.025), pct(period_slope_size_boot[b], 0.975)]} for b in BITS},
        'period_slope_pooled': {'slope': ols_slope([math.log(cells[(b, m)]['cap']) for b in BITS for m in MULS if cells[(b, m)]['deaths'] >= 10],
                                                   [math.log(cells[(b, m)]['q90']) for b in BITS for m in MULS if cells[(b, m)]['deaths'] >= 10]),
                                'ci': [pct(period_slope_pool_boot, 0.0249), pct(period_slope_pool_boot, 0.9749)]},
        'q90_ci': {'%d/%d' % (b, m): [pct(q90_boot[(b, m)], 0.025), pct(q90_boot[(b, m)], 0.975)] for b in BITS for m in MULS},
        'max_ci': {'%d/%d' % (b, m): [pct(max_boot[(b, m)], 0.025), pct(max_boot[(b, m)], 0.975)] for b in BITS for m in MULS},
    }
    obs_period_slopes = {}
    for b in BITS:
        obs_period_slopes[str(b)] = ols_slope([math.log(cells[(b, m)]['cap']) for m in MULS if cells[(b, m)]['deaths'] >= 10],
                                             [math.log(cells[(b, m)]['q90']) for m in MULS if cells[(b, m)]['deaths'] >= 10])
    obs_period_slopes['pooled'] = ols_slope([math.log(cells[(b, m)]['cap']) for b in BITS for m in MULS if cells[(b, m)]['deaths'] >= 10],
                                           [math.log(cells[(b, m)]['q90']) for b in BITS for m in MULS if cells[(b, m)]['deaths'] >= 10])
    boot['period_slope_observed'] = obs_period_slopes
    first_gt8 = {}
    for b in BITS:
        first_gt8[str(b)] = next((cells[(b, m)]['cap'] for m in MULS if cells[(b, m)]['max_period'] > 8), None)

    # 6. sample re-simulation using independent Python foldwalk reference (trial_idx=0: curve idx 0, rep 0)
    resim = 0; resim_mis = 0
    for bits in BITS:
        cv = curve_by_bi[(bits, 0)]
        for m in MULS:
            cap = m * A * J
            fw.simulate_trial.J = J
            sim = fw.simulate_trial(cv, W, 0, escape=True, max_steps=cap)
            want = esc[(bits, 0, 0, cap)]
            got = (sim['died'], sim['death_step'], sim['period'], sim['escapes'], sim['steps'])
            exp = (want['died'], want['death_step'], want['period'], want['escapes'], want['steps'])
            resim += 1
            if got != exp: resim_mis += 1
            simb = fw.simulate_trial(cv, 0, 0, escape=False, max_steps=cap)
            wantb = base[(bits, 0, 0, cap)]
            gotb = (simb['died'], simb['death_step'], simb['period'], simb['escapes'], simb['steps'])
            expb = (wantb['died'], wantb['death_step'], wantb['period'], wantb['escapes'], wantb['steps'])
            resim += 1
            if gotb != expb: resim_mis += 1

    # 7. compare recomputed summary
    bad = []
    cmp_rec(base_stats, S['baseline'], 'baseline', bad)
    cmp_rec(cell_list, S['cells'], 'cells', bad)
    cmp_rec(cell_fit, S['cell_fit'], 'cell_fit', bad)
    cmp_rec({'beta': beta, 'beta_size': {str(b): beta_size[b] for b in BITS}, 'chi2': chi2, 'dof': 11, 'chi2_p': chi2_p},
            {k: S[k] for k in ('beta', 'beta_size', 'chi2', 'dof', 'chi2_p')}, 'fit', bad)
    cmp_rec(boot, S['bootstrap'], 'bootstrap', bad)
    cmp_rec(first_gt8, S['first_period_gt8_cap'], 'first_gt8', bad)
    tot = {'total_deaths': sum(cells[(b, m)]['deaths'] for b in BITS for m in MULS),
           'deaths_le_8': sum(cells[(b, m)]['deaths_le_8'] for b in BITS for m in MULS),
           'total_censored': sum(cells[(b, m)]['censored'] for b in BITS for m in MULS),
           'total_steps': sum(cells[(b, m)]['total_steps'] for b in BITS for m in MULS),
           'total_escapes': sum(cells[(b, m)]['escapes'] for b in BITS for m in MULS),
           'total_additions': sum(cells[(b, m)]['total_additions'] for b in BITS for m in MULS)}
    cmp_rec(tot, {k: S[k] for k in tot}, 'totals', bad)

    # 8. supplementary 42-bit precision arm (30 new curves, same A/J/W/caps)
    supp_curves = json.load(open(os.path.join(BASE, 'curves1987_supp42.json'), encoding='utf-8'))
    SG = json.load(open(os.path.join(BASE, 'results_summary_supp42.json'), encoding='utf-8'))
    supp_cert_err = 0
    for c in supp_curves:
        p, b, r, z = c['p'], c['b'], c['r'], c.get('zeta')
        P = (c['P'][0], c['P'][1])
        ok = (c['A'] == 6 and c['bits'] == 42 and c['a'] % p == 0 and b % p != 0 and
              is_prime(p) and is_prime(r) and p % 3 == 1 and r % 3 == 1 and
              z is not None and z % p != 1 and pow(z, 3, p) == 1 and
              (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0 and pt_mul(r, P, p) is None and
              abs(r - (p + 1)) <= 2 * math.isqrt(p) + 2 and r > (p + 1 + 2 * math.isqrt(p) + 2) / 2)
        if not ok: supp_cert_err += 1
    supp_certified = len(supp_curves) - supp_cert_err
    se_raw = zlib.decompress(base64.b64decode(open(os.path.join(BASE, 'rows_supp42_escaped.b64'), 'r', encoding='ascii').read()))
    sb_raw = zlib.decompress(base64.b64decode(open(os.path.join(BASE, 'rows_supp42_baseline.b64'), 'r', encoding='ascii').read()))
    assert len(se_raw) == 7200 * 10 and len(sb_raw) == 7200 * 8
    esc_s = {}; base_s = {}
    pe = pb = 0
    for c in supp_curves:
        ci = c['idx']
        for rep in range(60):
            for m in MULS:
                cap = m * A * J
                a, period, escapes = struct.unpack_from('<IIH', se_raw, pe); pe += 10
                died = a & 1; ds = a >> 1; steps = ds if died else cap
                assert 0 <= steps <= cap
                esc_s[(ci, rep, cap)] = {'died': died, 'death_step': ds, 'period': period, 'escapes': escapes, 'steps': steps}
                a2, p2 = struct.unpack_from('<II', sb_raw, pb); pb += 8
                d2 = a2 & 1; ds2 = a2 >> 1; st2 = ds2 if d2 else cap
                base_s[(ci, rep, cap)] = {'died': d2, 'death_step': ds2, 'period': p2, 'escapes': 0, 'steps': st2}
    supp_r_by_idx = {c['idx']: c['r'] for c in supp_curves}
    supp_cells = []; supp_basestats = {}
    for m in MULS:
        cap = m * A * J
        cell = [esc_s[(c['idx'], rep, cap)] for c in supp_curves for rep in range(60)]
        deaths = sum(r['died'] for r in cell); periods = [r['period'] for r in cell if r['died']]
        hist = Counter(periods)
        exposure = sum(cap * cap / supp_r_by_idx[c['idx']] for c in supp_curves for rep in range(60))
        q = q90_of(periods)
        d = {'bits': 42, 'm': m, 'cap': cap, 'trials': 600, 'deaths': deaths, 'censored': 600 - deaths,
             'escapes': sum(r['escapes'] for r in cell), 'total_steps': sum(r['steps'] for r in cell),
             'total_additions': sum(r['steps'] + r['escapes'] for r in cell),
             'period_hist': {str(k): v for k, v in sorted(hist.items())},
             'deaths_le_8': sum(v for k, v in hist.items() if k <= 8),
             'max_period': max(periods) if periods else 0, 'min_period_gt_8': min(periods) if periods else 0,
             'exposure_sum': exposure, 'mean_exposure': exposure / 600.0, 'death_fraction': deaths / 600.0,
             'q90': q, 'max_over_cap': (max(periods) / cap) if periods else 0.0,
             'q90_over_cap': (q / cap) if periods else 0.0, 'sparse_lt10_deaths': deaths < 10}
        if deaths < 10:
            lam = pois_upper95(deaths)
            d['poisson_upper95_expected_deaths_in_600'] = lam
            d['poisson_upper95_death_fraction'] = lam / 600.0
            d['raw_q90_and_max_are_descriptive_only'] = True
        supp_cells.append(d)
        bc = [base_s[(c['idx'], rep, cap)] for c in supp_curves for rep in range(60)]
        bh = Counter(r['period'] for r in bc if r['died'])
        supp_basestats['42/%d' % m] = {'trials': 600, 'censored': sum(1 for r in bc if not r['died']),
                                       'period_hist': {str(k): v for k, v in sorted(bh.items())},
                                       'P_gt_8': sum(v for k, v in bh.items() if k > 8) / 600.0}
    cmp_rec(supp_cells, SG['cells'], 'supp.cells', bad)
    cmp_rec(supp_basestats, SG['baseline'], 'supp.baseline', bad)
    # q90 slope bootstraps for supp30, combined40, original10
    orig42 = [c for c in curves if c['bits'] == 42]
    orig_pm = {(c['idx'], m): [] for c in orig42 for m in MULS}
    for bits in [42]:
        for ci in range(10):
            for m in MULS:
                cap = m * A * J
                orig_pm[(ci, m)] = [esc[(42, ci, rep, cap)]['period'] for rep in range(60) if esc[(42, ci, rep, cap)]['died']]
    sp_pm = {(c['idx'], m): [esc_s[(c['idx'], rep, m * A * J)]['period'] for rep in range(60) if esc_s[(c['idx'], rep, m * A * J)]['died']] for c in supp_curves for m in MULS}
    comb_curves = orig42 + supp_curves
    comb_pm = {}
    for c in comb_curves:
        for m in MULS:
            comb_pm[(c['idx'], m)] = orig_pm.get((c['idx'], m), []) + sp_pm.get((c['idx'], m), [])
    def slope_from_periods(cvlist, pm, draws):
        xs = []; ys = []; qs = {}
        for m in MULS:
            vals = []
            for di in draws:
                vals.extend(pm[(cvlist[di]['idx'], m)])
            if len(vals) >= 10:
                q = q90_of(vals); qs[m] = q
                xs.append(math.log(m * A * J)); ys.append(math.log(q))
        return ols_slope(xs, ys), qs
    def slope_boot(cvlist, pm, seed=1987042):
        rr = random.Random(seed); vals = []
        obs, qs_obs = slope_from_periods(cvlist, pm, list(range(len(cvlist))))
        for _ in range(2000):
            draws = [rr.randrange(len(cvlist)) for _ in range(len(cvlist))]
            s, _ = slope_from_periods(cvlist, pm, draws)
            if s is not None: vals.append(s)
        return {'slope': obs, 'ci': [pct(vals, 0.025), pct(vals, 0.975)],
                'q90_by_cap': {str(k): v for k, v in qs_obs.items()}, 'B': 2000, 'n_valid': len(vals)}
    b_supp = slope_boot(supp_curves, sp_pm)
    b_comb = slope_boot(comb_curves, comb_pm)
    b_orig = slope_boot(orig42, orig_pm)
    cmp_rec(b_supp, SG['period_slope_supp30'], 'supp.slope30', bad)
    cmp_rec(b_comb, SG['period_slope_combined40'], 'supp.slope40', bad)
    cmp_rec(b_orig, SG['period_slope_original10'], 'supp.slope10', bad)
    # sample 8 supplementary rows (4 escaped + 4 baseline) from curve idx 10 rep 0
    supp_resim = 0; supp_resim_mis = 0
    cv10 = next(c for c in supp_curves if c['idx'] == 10)
    for m in MULS:
        cap = m * A * J
        fw.simulate_trial.J = J
        sim = fw.simulate_trial(cv10, W, 10, escape=True, max_steps=cap)
        want = esc_s[(10, 0, cap)]
        supp_resim += 1
        if (sim['died'], sim['death_step'], sim['period'], sim['escapes'], sim['steps']) != (want['died'], want['death_step'], want['period'], want['escapes'], want['steps']):
            supp_resim_mis += 1
        simb = fw.simulate_trial(cv10, 0, 10, escape=False, max_steps=cap)
        wantb = base_s[(10, 0, cap)]
        supp_resim += 1
        if (simb['died'], simb['death_step'], simb['period'], simb['escapes'], simb['steps']) != (wantb['died'], wantb['death_step'], wantb['period'], wantb['escapes'], wantb['steps']):
            supp_resim_mis += 1

    out = {
        'ok': cert_err == 0 and supp_cert_err == 0 and len(bad) == 0 and resim_mis == 0 and supp_resim_mis == 0,
        'curves_certified': certified,
        'supp_curves_certified': supp_certified,
        'cert_errors': cert_err + supp_cert_err,
        'cells': len(cells),
        'escaped_rows': 7200,
        'baseline_rows': 7200,
        'deaths': tot['total_deaths'],
        'deaths_le_8': tot['deaths_le_8'],
        'censored': tot['total_censored'],
        'beta': round(beta, 4),
        'beta_ci': [round(x, 4) for x in boot['beta_ci']],
        'chi2': round(chi2, 3),
        'chi2_p': round(chi2_p, 4),
        'hazard_slope': round(boot['slope_hazard_vs_exposure']['slope'], 3),
        'period_pooled_slope': round(obs_period_slopes['pooled'], 3),
        'baseline_P_gt_8_total': sum(v['P_gt_8'] for v in base_stats.values()),
        'resimulated_rows': resim,
        'resim_mismatches': resim_mis,
        'supp_resimulated_rows': supp_resim,
        'supp_resim_mismatches': supp_resim_mis,
        'summary_mismatches': len(bad),
        'sparse_cells': sum(1 for c in cell_list if c.get('sparse_lt10_deaths')),
        'combined42_q90_slope': round(b_comb['slope'], 4),
        'combined42_q90_ci': [round(b_comb['ci'][0], 4), round(b_comb['ci'][1], 4)],
        'supp42_q90_slope': round(b_supp['slope'], 4),
        'supp42_q90_ci': [round(b_supp['ci'][0], 4), round(b_supp['ci'][1], 4)],
        'combined42_ci_in_band': bool(0.5 <= b_comb['ci'][0] and b_comb['ci'][1] <= 1.5),
    }
    print('verify elapsed %.2fs bad=%s' % (time.time() - t0, bad[:3]), file=sys.stderr)
    print(json.dumps(out, separators=(',', ':'), sort_keys=True))

if __name__ == '__main__':
    main()
