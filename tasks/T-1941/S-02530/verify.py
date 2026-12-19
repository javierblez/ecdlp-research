#!/usr/bin/env python3
"""T-1941 verifier. Re-scores T-1831 from the S-02372 rows with the end-game term inside the
prediction. Nothing from that submission is executed; its data were decoded as text.
"""
import base64, json, math, os, random, sys, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
W, DB, A = 64, 10, 2
POW = 1 << DB
MS = (1, 2, 4, 8, 16)
JS = (16, 64, 256, 1024)
BITS = (36, 40)
KT = (0.43, 0.70)        # the kappa range of S-02413, named in the task statement
KW = (0.43, 1.264)       # widened by the direct measurements of S-02491 and S-02527
OUT = {}

d = json.load(open(os.path.join(HERE, 'data.json')))
cols = json.loads(zlib.decompress(base64.b64decode(d['b64'])).decode())
rows = [dict(zip(d['cols'], t)) for t in zip(*cols)]
curves = json.loads(zlib.decompress(base64.b64decode(d['curves_b64'])).decode())
OUT['rows'] = len(rows)
OUT['curves'] = len(curves)
OUT['source_sha256_prefix'] = d['source_sha256'][:16]
OUT['source_row_field_counts'] = d['source_row_field_counts']
OUT['recovered_scalar_columns_present'] = d['source_row_field_counts'] != [13]

def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    dd, s = n - 1, 0
    while dd % 2 == 0: dd //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, dd, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    if P[0] == Q[0]:
        if (P[1] + Q[1]) % p == 0: return None
        l = 3 * P[0] * P[0] * pow(2 * P[1], -1, p) % p
    else:
        l = (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p) % p
    x = (l * l - P[0] - Q[0]) % p
    return (x, (l * (P[0] - x) - P[1]) % p)

def ec_mul(k, P, p):
    R = None
    while k:
        if k & 1: R = ec_add(R, P, p)
        P = ec_add(P, P, p); k >>= 1
    return R

cert = 0
for row in curves:
    i, bits, p, r, px, py, bb = row
    ok = (is_prime(p) and is_prime(r) and p + 1 == 6 * r
          and (py * py - px * px * px - bb) % p == 0
          and ec_mul(r, (px, py), p) is None and ec_mul(1, (px, py), p) is not None)
    cert += int(ok)
OUT['curves_certified'] = cert
OUT['cert_errors'] = len(curves) - cert
# p = 6r - 1 means p = 2 mod 3, so j = 0 is supersingular here and there is no order-3
# endomorphism over F_p: the fold is the negation map alone, A = 2.
OUT['all_p_are_2_mod_3'] = all(row[2] % 3 == 2 for row in curves)

cells = {}
cens = badrel = 0
for x in rows:
    badrel += x['badrel']
    if x['cens']: cens += 1; continue
    cells.setdefault((x['bits'], x['J'], x['m'], x['esc']), []).append(x)
OUT['censored'] = cens
OUT['bad_relations'] = badrel
OUT['cells'] = len(cells)
nz = [x for x in rows if x['dps']]
OUT['rows_with_nonzero_dps'] = len(nz)
OUT['nonzero_dps_all_censored'] = all(x['cens'] for x in nz)
OUT['additive_share_measurable_from_rows'] = len([x for x in rows if x['dps'] and not x['cens']]) > 0

def mean(v): return sum(v) / len(v)
def bycurve(rs):
    g = {}
    for x in rs: g.setdefault(x['cidx'], []).append(x)
    return g
def boot(bits, J, m, reps=1000, seed=1941):
    a, b = cells[(bits, J, m, 0)], cells[(bits, J, m, 1)]
    d0, d1 = bycurve(a), bycurve(b)
    cus = sorted(set(d0) & set(d1))
    g = random.Random(seed); out = []
    for _ in range(reps):
        pick = [g.choice(cus) for _ in cus]
        out.append(sum(y['adds'] for c in pick for y in d0[c]) /
                   sum(y['adds'] for c in pick for y in d1[c]))
    out.sort()
    return (sum(y['adds'] for y in a) / sum(y['adds'] for y in b),
            out[int(0.025 * reps)], out[int(0.975 * reps)])

res = {}
nb = nc = nw = n16b = n16c = tot = tot16 = 0
flips, shares_other = [], []
for bits in BITS:
    for J in JS:
        x = POW / (A * J)
        R = math.sqrt(1 + x)
        for m in MS:
            meas, cl, ch = boot(bits, J, m)
            da = mean([y['adds'] for y in cells[(bits, J, m, 1)]])
            fs = [k * W * POW / da for k in KT]
            fw = [k * W * POW / da for k in KW]
            band = sorted(R * (1 - f) + f for f in fs)
            bandw = sorted(R * (1 - f) + f for f in fw)
            ib = cl <= R <= ch
            ic = not (band[1] < cl or band[0] > ch)
            iw = not (bandw[1] < cl or bandw[0] > ch)
            res[(bits, J, m)] = (meas, cl, ch, R, band, ib, ic, iw, mean(fs))
            if J == 16:
                tot16 += 1; n16b += ib; n16c += ic
            else:
                tot += 1; nb += ib; nc += ic; nw += iw
                if ic and not ib: flips.append(mean(fs))
                else: shares_other.append(mean(fs))
            print('%-4d J=%-5d x=%-6.2f m=%-3d meas %.4f [%.4f, %.4f]  bare %.4f  corrected [%.4f, %.4f]  f %.3f-%.3f  %s/%s'
                  % (bits, J, x, m, meas, cl, ch, R, band[0], band[1], fs[0], fs[1],
                     'in' if ib else 'out', 'in' if ic else 'out'))
OUT['cells_scored_excl_J16'] = tot
OUT['bare_contained'] = nb
OUT['corrected_contained'] = nc
OUT['wide_contained'] = nw
OUT['J16_cells'] = tot16
OUT['J16_bare_contained'] = n16b
OUT['J16_corrected_contained'] = n16c
OUT['flips'] = len(flips)
OUT['flip_share_mean'] = round(mean(flips), 4) if flips else 0.0
OUT['other_share_mean'] = round(mean(shares_other), 4)
OUT['share_min'] = round(min(v[8] for v in res.values()), 4)
OUT['share_max'] = round(max(v[8] for v in res.values()), 4)

surv = [k for k, v in res.items() if k[1] != 16 and not v[6]]
bym = {}
for (_, _, m) in surv: bym[m] = bym.get(m, 0) + 1
OUT['surviving_exclusions'] = len(surv)
OUT['surviving_at_m16'] = bym.get(16, 0)
OUT['surviving_at_m_ge_8'] = bym.get(8, 0) + bym.get(16, 0)
OUT['series_per_m_excl_J16'] = 6

def slope(xs, ys):
    mx, my = mean(xs), mean(ys)
    return sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)
lm = [math.log(m) for m in MS]
sl = {}
for bits in BITS:
    for J in JS:
        sl[(bits, J)] = (slope(lm, [math.log(res[(bits, J, m)][0]) for m in MS]),
                         slope(lm, [math.log(mean(res[(bits, J, m)][4])) for m in MS]))
nonJ16 = [v[0] for k, v in sl.items() if k[1] != 16]
OUT['mslope_mean_excl_J16'] = round(mean(nonJ16), 4)
OUT['mslope_min_excl_J16'] = round(min(nonJ16), 4)
OUT['mslope_max_excl_J16'] = round(max(nonJ16), 4)
OUT['mslope_pred_mean_excl_J16'] = round(mean([v[1] for k, v in sl.items() if k[1] != 16]), 4)

print()
print(json.dumps(OUT, indent=1, sort_keys=True))
res2 = {k: OUT[k] for k in ('rows', 'curves', 'curves_certified', 'cert_errors', 'censored',
                            'bad_relations', 'cells', 'rows_with_nonzero_dps',
                            'nonzero_dps_all_censored', 'additive_share_measurable_from_rows',
                            'recovered_scalar_columns_present', 'all_p_are_2_mod_3',
                            'cells_scored_excl_J16', 'bare_contained', 'corrected_contained',
                            'wide_contained', 'J16_bare_contained', 'J16_corrected_contained',
                            'flips', 'flip_share_mean', 'other_share_mean',
                            'surviving_exclusions', 'surviving_at_m16', 'surviving_at_m_ge_8',
                            'mslope_mean_excl_J16', 'source_sha256_prefix')}
print('ECDLP_RESULT_JSON: ' + json.dumps(res2, sort_keys=True))
