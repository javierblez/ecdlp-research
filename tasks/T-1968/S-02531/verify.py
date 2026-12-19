"""Verifier for T-1968 artifacts.

Fresh Python verification: certifies all 80 curves from their parameters,
decodes the packed escape-free and escaped-walk rows, recomputes the readouts
from the packed data (checking results_summary.json), and re-simulates a
deterministic sample of rows exactly from the recorded seed rule using the
independent Python reference foldwalk.py.  Prints one compact JSON object on
the final stdout line.
"""
import base64
import json
import math
import os
import struct
import sys
import time
import zlib
from collections import Counter, defaultdict

BASE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE)
import foldwalk as fw

J_LIST = (64, 128, 256, 512)
KINDS = ('a2', 'a6')
BITS = (40, 44)
WS = (2, 4, 8)


def pois_cdf(k, lam):
    if lam <= 0:
        return 1.0
    if k < 0:
        return 0.0
    s = 0.0
    term = math.exp(-lam)
    for i in range(0, k + 1):
        if i > 0:
            term *= lam / i
        s += term
    return min(1.0, s)


def pois_ci(d, alpha=0.05):
    if d == 0:
        return 0.0, -math.log(alpha / 2.0)
    lo_l, lo_h = 0.0, d + 10 * math.sqrt(d) + 20
    for _ in range(80):
        mid = 0.5 * (lo_l + lo_h)
        if 1.0 - pois_cdf(d - 1, mid) < alpha / 2.0:
            lo_l = mid
        else:
            lo_h = mid
    lo = 0.5 * (lo_l + lo_h)
    hi_l, hi_h = 0.0, d + 10 * math.sqrt(d) + 20
    for _ in range(80):
        mid = 0.5 * (hi_l + hi_h)
        if pois_cdf(d, mid) > alpha / 2.0:
            hi_l = mid
        else:
            hi_h = mid
    hi = 0.5 * (hi_l + hi_h)
    return lo, hi


def main():
    t_start = time.time()
    curves = json.load(open(os.path.join(BASE, 'curves.json'), encoding='utf-8'))
    curve_by_id = {c['id']: c for c in curves}
    summary = json.load(open(os.path.join(BASE, 'results_summary.json'), encoding='utf-8'))

    # ---- 1. certify all curves from their own parameters ----
    cert_errors = 0
    for c in curves:
        ok = fw.curve_ok(c)
        # additional fold-specific checks
        if c['A'] == 6:
            z = c.get('zeta')
            p = c['p']
            ok = ok and z is not None and z % p != 1 and pow(z, 3, p) == 1
            ok = ok and c['a'] % p == 0
        else:
            ok = ok and c['A'] == 2 and c['a'] % c['p'] != 0
        if not ok:
            cert_errors += 1
    curves_certified = len(curves) - cert_errors

    # ---- 2. decode packed rows ----
    raw_esc = zlib.decompress(base64.b64decode(open(os.path.join(BASE, 'rows_escaped.b64'), 'r', encoding='ascii').read()))
    raw_base = zlib.decompress(base64.b64decode(open(os.path.join(BASE, 'rows_baseline.b64'), 'r', encoding='ascii').read()))
    rows_escaped = len(raw_esc) // 10
    rows_baseline = len(raw_base) // 8
    assert len(raw_esc) == rows_escaped * 10
    assert len(raw_base) == rows_baseline * 8

    # unpack escaped rows in deterministic cell order
    esc_rows = {}
    pos = 0
    for kind in KINDS:
        for bits in BITS:
            for J in J_LIST:
                for W in WS:
                    A = 2 if kind == 'a2' else 6
                    cell = []
                    for tr in range(600):
                        a, period, escapes = struct.unpack_from('<IIH', raw_esc, pos)
                        pos += 10
                        died = a & 1
                        death_step = a >> 1
                        cap = 200 * A * J
                        steps = death_step if died else cap
                        assert 0 <= steps <= cap
                        if died:
                            assert period >= 1 and period <= death_step and death_step > 0
                        else:
                            assert death_step == 0 and period == 0 and steps == cap
                        assert escapes < 65536
                        cell.append({'trial_idx': tr, 'died': died, 'death_step': death_step, 'period': period, 'escapes': escapes, 'steps': steps, 'cap': cap})
                    esc_rows[(kind, bits, J, W)] = cell
    # unpack baseline rows
    base_rows = {}
    pos = 0
    for kind in KINDS:
        for bits in BITS:
            for J in J_LIST:
                A = 2 if kind == 'a2' else 6
                cell = []
                for tr in range(600):
                    a, period = struct.unpack_from('<II', raw_base, pos)
                    pos += 8
                    died = a & 1
                    death_step = a >> 1
                    cap = 200 * A * J
                    steps = death_step if died else cap
                    assert 0 <= steps <= cap
                    if died:
                        assert period >= 1 and period <= death_step and death_step > 0
                    else:
                        assert death_step == 0 and period == 0 and steps == cap
                    cell.append({'trial_idx': tr, 'died': died, 'death_step': death_step, 'period': period, 'escapes': 0, 'steps': steps, 'cap': cap})
                base_rows[(kind, bits, J)] = cell

    # ---- 3. recompute baseline histograms and pooled P(period > W) ----
    summary_mismatches = 0
    pooled = {}
    for kind in KINDS:
        A = 2 if kind == 'a2' else 6
        for J in J_LIST:
            h = Counter()
            cens = 0
            tot = 0
            for bits in BITS:
                for r in base_rows[(kind, bits, J)]:
                    tot += 1
                    if r['died']:
                        h[r['period']] += 1
                    else:
                        cens += 1
            denom = tot - cens
            pooled[(A, J)] = {
                'hist': dict(sorted(h.items())),
                'P_gt_2': sum(v for k, v in h.items() if k > 2) / denom,
                'P_gt_4': sum(v for k, v in h.items() if k > 4) / denom,
                'P_gt_8': sum(v for k, v in h.items() if k > 8) / denom,
                'denom': denom, 'censored': cens, 'total': tot,
            }
            key = 'A%d_J%d' % (A, J)
            ps = summary['pooled_escape_free'][key]
            hist_str = {str(k): v for k, v in pooled[(A, J)]['hist'].items()}
            if ps['period_hist'] != hist_str or abs(ps['P_gt_2'] - pooled[(A, J)]['P_gt_2']) > 1e-12 or abs(ps['P_gt_4'] - pooled[(A, J)]['P_gt_4']) > 1e-12 or abs(ps['P_gt_8'] - pooled[(A, J)]['P_gt_8']) > 1e-12:
                summary_mismatches += 1

    # ---- 4. recompute escaped-cell readouts and compare with summary ----
    stat_by_key = {}
    for s in summary['escaped_cells']:
        stat_by_key[(s['kind'], s['bits'], s['J'], s['W'])] = s
    total_deaths = 0
    period_le_W = 0
    max_period = 0
    for key, cell in esc_rows.items():
        kind, bits, J, W = key
        A = 2 if kind == 'a2' else 6
        s = stat_by_key[key]
        deaths = sum(r['died'] for r in cell)
        total_deaths += deaths
        total_steps = sum(r['steps'] for r in cell)
        total_esc = sum(r['escapes'] for r in cell)
        leW = sum(1 for r in cell if r['died'] and r['period'] <= W)
        period_le_W += leW
        hist = Counter(r['period'] for r in cell if r['died'])
        mp = max(hist) if hist else 0
        max_period = max(max_period, mp)
        pred = (1.0 / (A * J)) * pooled[(A, J)]['P_gt_%d' % W]
        rate = deaths / total_steps
        lo, hi = pois_ci(deaths)
        small = {str(k): v for k, v in sorted(hist.items()) if k <= 20}
        long_keys = [k for k in hist if k > 20]
        long_count = sum(hist[k] for k in long_keys)
        long_min = min(long_keys) if long_keys else 0
        long_max = max(long_keys) if long_keys else 0
        checks = [
            s['deaths'] == deaths,
            s['deaths_le_W'] == leW,
            s['total_steps'] == total_steps,
            s['total_escapes'] == total_esc,
            s['period_hist_small'] == small,
            s['long_count'] == long_count,
            s['long_min'] == long_min,
            s['long_max'] == long_max,
            abs(s['residual_rate'] - rate) <= 1e-15 * max(1.0, rate),
            abs(s['pred_rate'] - pred) <= 1e-15 * max(1e-12, pred),
            abs(s['residual_rate_lo'] - lo / total_steps) <= 1e-15 * max(1.0, rate),
            abs(s['residual_rate_hi'] - hi / total_steps) <= 1e-15 * max(1.0, rate),
        ]
        if pred > 0:
            checks.append(abs(s['ratio_meas_over_pred'] - rate / pred) <= 1e-9 * max(1.0, abs(rate / pred)))
        else:
            checks.append(s['ratio_meas_over_pred'] is None)
        if not all(checks):
            summary_mismatches += 1

    # ---- 5. deterministic sample re-simulation from the seed rule ----
    samples = []
    # one death per escaped cell (the earliest-dying trial, if any exists)
    for key in sorted(esc_rows):
        cell = esc_rows[key]
        died_rows = [r for r in cell if r['died']]
        if died_rows:
            r = min(died_rows, key=lambda z: (z['death_step'], z['trial_idx']))
            samples.append((key, 'died', r))
    # a few surviving rows spanning sizes, J, W and both fold orders
    survivor_keys = [
        ('a2', 44, 64, 8), ('a6', 44, 64, 8),
        ('a2', 40, 128, 4), ('a6', 40, 128, 4),
        ('a6', 44, 512, 8), ('a2', 44, 512, 8),
    ]
    for key in survivor_keys:
        cell = esc_rows[key]
        for r in cell:
            if not r['died']:
                samples.append((key, 'survivor', r))
                break
    # baseline sample rows
    for key in [('a2', 40, 64), ('a6', 40, 64), ('a2', 44, 64), ('a6', 44, 64)]:
        samples.append((key, 'baseline', base_rows[key][0]))

    resimulated = 0
    resim_mismatches = 0
    resim_steps = 0
    for key, tag, r in samples:
        kind, bits, J = key[0], key[1], key[2]
        curve = curve_by_id['%s_%d_%02d' % (kind, bits, r['trial_idx'] % 20)]
        fw.simulate_trial.J = J
        if tag == 'baseline':
            sim = fw.simulate_trial(curve, 0, r['trial_idx'], escape=False)
        else:
            W = key[3]
            sim = fw.simulate_trial(curve, W, r['trial_idx'], escape=True)
        resimulated += 1
        resim_steps += r['steps']
        got = (sim['died'], sim['death_step'], sim['period'], sim['escapes'], sim['steps'], sim['cap'])
        exp = (r['died'], r['death_step'], r['period'], r['escapes'], r['steps'], r['cap'])
        if got != exp:
            resim_mismatches += 1
            print('MISMATCH', key, tag, r['trial_idx'], exp, got, file=sys.stderr)

    result = {
        'ok': cert_errors == 0 and summary_mismatches == 0 and resim_mismatches == 0,
        'curves_certified': curves_certified,
        'cert_errors': cert_errors,
        'rows_baseline': rows_baseline,
        'rows_escaped': rows_escaped,
        'cells_baseline': len(base_rows),
        'cells_escaped': len(esc_rows),
        'resimulated_rows': resimulated,
        'resim_mismatches': resim_mismatches,
        'summary_mismatches': summary_mismatches,
        'deaths_period_le_W': period_le_W,
        'total_deaths': total_deaths,
        'max_residual_period': max_period,
    }
    print('verify elapsed %.1fs, resimulated steps %d' % (time.time() - t_start, resim_steps), file=sys.stderr)
    print(json.dumps(result, separators=(',', ':'), sort_keys=True))


if __name__ == '__main__':
    main()
