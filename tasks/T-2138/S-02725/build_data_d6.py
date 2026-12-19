#!/usr/bin/env python3
# Build final T-2138 degree-6 data from explore_d6_out.json: exact resultant/v_p for all 543 extra
# pairs, exact over-lift flags, U_A orbit catalogs with union gcd checks, compact data pack.
import base64, collections, hashlib, json, lzma, math, os, time
from base2128 import cyclotomic, xpows_mod_phi, resultant_actual, vp, gcd_deg

t0 = time.time()
src = json.load(open('explore_d6_out.json', encoding='utf-8'))
cells = src['cells']; cats = src['exception_catalogs']
PHI = {}; XP = {}
def getphi(A):
    if A not in PHI:
        PHI[A] = cyclotomic(A); XP[A] = xpows_mod_phi(PHI[A], 4 * A + 5)
    return PHI[A], XP[A]

out_cells = []
dg_hist = collections.Counter(); eq = gt = lt = 0; over_rows = []; lift_eq_over = 0; lift_mismatch = []
r_power_count = 0; extra_total = 0; univ_total = 0; c3_total = 0
for c in cells:
    A = c['A']; p = c['p']; phi, xp = getphi(A)
    rows = []; dg_extra = collections.Counter(); ov = 0; lf_cnt = 0
    for r in c['pairs']:
        a, b, dg, lf, univ = r
        if univ:
            rows.append([a, b, dg, 1, 0, 0, 0, None])
            univ_total += 1
        else:
            R = resultant_actual(phi, xp, a, b)
            v = vp(R, p) if R != 0 else None
            if R == 0: lt += 1
            if v is not None:
                if v == dg: eq += 1
                elif v > dg:
                    gt += 1; ov += 1; over_rows.append([A, p, a, b, dg, lf, v, R])
                    if abs(R) == p ** v:
                        r_power_count += 1
                else: lt += 1
            rows.append([a, b, dg, 0, 1 if lf else 0, 1 if (v is not None and v > dg) else 0, R, v])
            dg_extra[dg] += 1; dg_hist[dg] += 1; extra_total += 1
            if bool(lf) == (v is not None and v > dg): lift_eq_over += 1
            else: lift_mismatch.append([A, p, a, b, lf, v, dg])
            if lf: lf_cnt += 1
        c3_total += 1
    out_cells.append({'A': A, 'p': p, 'm': c['m'], 'g': c['g'], 'c2': c['c2'], 'c3': c['c3'],
                      'univ': c['univ'], 'extra': c['extra'], 'over': ov, 'frob': c['frob'],
                      'pairs': rows, 'dg_extra_hist': {str(k): v for k, v in sorted(dg_extra.items())}})
# exception catalogs with union gcd checks and over-orbit accounting
out_cats = {}
over_orbits_total = 0; over_positive_total = 0; bad_union_total = 0; union_total = 0
orbit_sizes = collections.Counter(); inter_hist = collections.Counter(); orbit_hit = 0
for key, cat in cats.items():
    A = cat['A']; p = cat['p']; key_cell = next(c for c in out_cells if c['A'] == A and c['p'] == p)
    phi, xp = getphi(A)
    extra_rows = [r for r in key_cell['pairs'] if not r[3]]
    extra = [(r[0], r[1]) for r in extra_rows]
    dgmap = {(r[0], r[1]): r[2] for r in extra_rows}
    overmap = {(r[0], r[1]): bool(r[5]) for r in extra_rows}
    units = [u for u in range(1, A) if math.gcd(u, A) == 1]
    orb_map = {}
    for (a, b) in extra:
        orb = frozenset((u * a % A, u * b % A) for u in units)
        orb_map.setdefault(orb, []).append((a, b))
    union = set()
    for orb in orb_map: union |= set(orb)
    bad_u = 0; uhist = collections.Counter()
    for (a, b) in union:
        dg = gcd_deg(phi, a, b, p)
        if dg <= 0: bad_u += 1
        uhist[dg] += 1
    over_orbs = 0; over_pos = 0
    orbits_out = []
    for orb, acts in sorted(orb_map.items(), key=lambda kv: (len(kv[0]), sorted(kv[1]))):
        has_ov = any(overmap[x] for x in acts)
        if has_ov:
            over_orbs += 1; over_pos += len(orb)
        orbits_out.append({'size': len(orb), 'actual': [list(x) for x in sorted(acts)],
                           'dgs': sorted(set(dgmap[x] for x in acts)),
                           'over_lift': sorted([list(x) for x in acts if overmap[x]]), 'has_over': has_ov})
        orbit_sizes[len(orb)] += 1; orbit_hit += 1
    for v in orb_map.values(): inter_hist[len(v)] += 1
    union_total += len(union); bad_union_total += bad_u; over_orbits_total += over_orbs; over_positive_total += over_pos
    osh = collections.Counter(len(o) for o in orb_map)
    ish = collections.Counter(len(v) for v in orb_map.values())
    out_cats[key] = {'A': A, 'p': p, 'g2': cat['g2'], 'num_orbits': len(orb_map), 'union_size': len(union),
                     'orbit_size_hist': {str(k): v for k, v in sorted(osh.items())},
                     'intersection_hist': {str(k): v for k, v in sorted(ish.items())},
                     'orbits': orbits_out, 'bad_union': bad_u, 'dg_union_hist': {str(k): v for k, v in sorted(uhist.items())},
                     'over_orbits': over_orbs, 'over_positive_pairs': over_pos}
exc_cells = sorted([[cat['A'], cat['p']] for cat in out_cats.values()])
summary = {
    'cells': len(out_cells), 'primes': len(set(c['p'] for c in out_cells)),
    'total_c3': c3_total, 'universal': univ_total, 'extra': extra_total,
    'eq': eq, 'overlift': gt, 'under_or_zero_extra': lt, 'lift_equals_exact_over': lift_eq_over,
    'lift_mismatch': lift_mismatch, 'dg_extra_hist': {str(k): v for k, v in sorted(dg_hist.items())},
    'exception_cells': exc_cells, 'exception_count': len(exc_cells),
    'overlift_actual_rows': over_rows, 'overlift_cells': sorted(set((r[0], r[1]) for r in over_rows)),
    'overlift_R_power_count': r_power_count, 'overlift_v_equals_2dg': all(r[6] == 2 * r[4] for r in over_rows),
    'orbit_hit': orbit_hit, 'orbit_size_hist': {str(k): v for k, v in sorted(orbit_sizes.items())},
    'actual_per_orbit_hist': {str(k): v for k, v in sorted(inter_hist.items())},
    'union_total': union_total, 'bad_union': bad_union_total,
    'overlift_orbits': over_orbits_total, 'overlift_positive_pairs': over_positive_total,
    'c2_ok_cells': sum(1 for c in out_cells if c['c2'] == (1 if c['A'] % 2 == 0 else 0)),
    'frob_ok_exception_cells': sum(1 for c in out_cells if c['extra'] > 0 and c['frob']),
    'elapsed': round(time.time() - t0, 2),
}
data = {'schema': 't2138.d6/1', 'cells': out_cells, 'exception_catalogs': out_cats, 'summary': summary}
raw = json.dumps(data, separators=(',', ':')).encode('utf-8')
z = lzma.compress(raw, preset=9); b85 = base64.b85encode(z)
open('data_d6_2138.json.lzma.b85', 'wb').write(b85)
open('data_d6_2138.slim.json', 'wb').write(raw)
print('slim raw', len(raw), 'lzma', len(z), 'b85', len(b85))
print('summary', json.dumps({k: v for k, v in summary.items() if k not in ('exception_cells', 'overlift_actual_rows')}))
print('overlift rows', summary['overlift_actual_rows'])
print('sha raw', hashlib.sha256(raw).hexdigest(), 'sha b85', hashlib.sha256(b85).hexdigest())
