#!/usr/bin/env python3
# T-2172 producer: p=59, A=116k (k=1..6) second over-lift family; exact R/v_59 for all over-lift
# actual pairs (12 per cell, 72 total), Hensel lift flags for all extra pairs, U_A orbit catalogs.
import base64, collections, hashlib, json, lzma, math, time
from base2128 import (Field, find_irreducible, find_primitive_root, prime_divs, cyclotomic, gcd_deg,
                      lift_root_ext, order_mod, resultant_actual, vp, xpows_mod_phi)

P = 59; T0 = time.time()
cells = []; cats = {}; summary_cells = []; over_rows_all = []
for k in range(1, 7):
    A = 116 * k; d = order_mod(P, A); phi = cyclotomic(A); n = len(phi) - 1
    xp = xpows_mod_phi(phi, 4 * A + 5)
    mod = find_irreducible(P, d, 1000003 * A + P + d)
    F = Field(P, d, mod); g = find_primitive_root(F, A, 2000003 * A + P)
    one = F.one(); zero = F.zero()
    powg = [one]
    for _ in range(1, A): powg.append(F.mul(powg[-1], g))
    assert F.mul(powg[A - 1], g) == one
    pos = {tuple(v): a for a, v in enumerate(powg)}
    assert len(pos) == A
    a2 = A // 2
    c2 = 1 if (F.mul(powg[a2], powg[a2]) == one and F.add(one, powg[a2]) == zero) else 0
    idx_nz = []; vals = []
    for a in range(A):
        den = F.add(powg[a], one)
        if den != zero: idx_nz.append(a); vals.append(den)
    pref = [one]
    for v in vals: pref.append(F.mul(pref[-1], v))
    cur = F.inv(pref[-1]); invs = [None] * len(vals)
    for j in range(len(vals) - 1, -1, -1):
        invs[j] = F.mul(cur, pref[j]); cur = F.mul(cur, vals[j])
    pairs = []
    for a, iv in zip(idx_nz, invs):
        b = pos.get(tuple(F.neg(iv)))
        if b is not None: pairs.append((a, b))
    pairs.sort()
    universal = [(A // 3, A // 3), (2 * A // 3, 2 * A // 3)] if A % 3 == 0 else []
    assert all(x in pairs for x in universal)
    extra = [x for x in pairs if x not in universal]
    g2, pows2 = lift_root_ext(F, g, A, P); p2 = P * P
    lf_map = {}
    for (a, b) in extra:
        lo = pows2[a + b]; lb = pows2[b]
        lf_map[(a, b)] = all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d))
    units = [u for u in range(1, A) if math.gcd(u, A) == 1]
    orb_map = {}
    for (a, b) in extra:
        orb = frozenset((u * a % A, u * b % A) for u in units)
        orb_map.setdefault(orb, []).append((a, b))
    flagged = set(x for x in extra if lf_map[x])
    over_orbs = {orb: acts for orb, acts in orb_map.items() if any(x in flagged for x in acts)}
    over_actual = set(x for orb, acts in over_orbs.items() for x in acts)
    assert over_actual == flagged
    # exact resultants for over-lift actual pairs only
    rows = []; ov = 0; dg_hist = collections.Counter(); flagged_eq_over = 0
    for (a, b) in extra:
        dg = gcd_deg(phi, a, b, P)
        dg_hist[dg] += 1
        if (a, b) in over_actual:
            R = resultant_actual(phi, xp, a, b); v = vp(R, P) if R != 0 else None
            assert R != 0 and v > dg
            ov += 1; over_rows_all.append([k, A, P, a, b, dg, 1, v, R])
            rows.append([a, b, dg, 1, 1, R, v])
        else:
            rows.append([a, b, dg, 0, 0, None, None])
        if lf_map[(a, b)] == ((a, b) in over_actual): flagged_eq_over += 1
    # orbit catalog and union positive-gcd direct field evaluation
    union_map = {}
    orbits_out = []; ov_orb_c = 0; ov_pos_c = 0
    bad_u = 0
    for orb, acts in sorted(orb_map.items(), key=lambda kv: (len(kv[0]), sorted(kv[1]))):
        has_ov = orb in over_orbs
        if has_ov: ov_orb_c += 1; ov_pos_c += len(orb)
        a0, b0 = acts[0]
        for u in units:
            aa = u * a0 % A; bb = u * b0 % A
            if (aa, bb) in union_map: continue
            union_map[(aa, bb)] = (a0, b0, u)
            v = pow(u, -1, A)
            val = F.add(F.add(powg[(v * (aa + bb)) % A], powg[(v * bb) % A]), one)
            if val != zero: bad_u += 1
        orbits_out.append({'size': len(orb), 'actual': [list(x) for x in sorted(acts)],
                           'dgs': sorted(set(next(r[2] for r in rows if r[0] == x[0] and r[1] == x[1]) for x in acts)),
                           'over_lift': [list(x) for x in sorted(acts) if (x in over_actual)], 'has_over': has_ov})
    osh = collections.Counter(len(o) for o in orb_map); ish = collections.Counter(len(v) for v in orb_map.values())
    frob = all(((P * a) % A, (P * b) % A) in set(extra) for (a, b) in extra)
    ov_frob = all(((P * a) % A, (P * b) % A) in over_actual for (a, b) in over_actual)
    cat = {'k': k, 'A': A, 'p': P, 'd': d, 'g2': g2, 'num_orbits': len(orb_map), 'union_size': len(union_map),
           'orbit_size_hist': {str(kk): v for kk, v in sorted(osh.items())},
           'intersection_hist': {str(kk): v for kk, v in sorted(ish.items())},
           'orbits': orbits_out, 'over_orbits': ov_orb_c, 'over_positive_pairs': ov_pos_c,
           'bad_union': bad_u, 'over_actual': len(over_actual), 'flagged': len(flagged),
           'flagged_eq_over': flagged_eq_over}
    cats[str(k)] = cat
    cells.append({'k': k, 'A': A, 'p': P, 'd': d, 'mod': mod, 'g': g, 'c2': c2, 'c3': len(pairs),
                  'univ': len(universal), 'extra': len(extra), 'over': ov, 'frob': frob, 'ov_frob': ov_frob,
                  'extra_rows': rows, 'dg_extra_hist': {str(kk): v for kk, v in sorted(dg_hist.items())}})
    summary_cells.append({'k': k, 'A': A, 'd': d, 'phi': n, 'c3': len(pairs), 'univ': len(universal),
                          'extra': len(extra), 'over': ov, 'flagged': len(flagged), 'over_actual': len(over_actual),
                          'orbits': len(orb_map), 'orbit_size_hist': cat['orbit_size_hist'],
                          'intersection_hist': cat['intersection_hist'], 'union_size': len(union_map),
                          'over_orbits': ov_orb_c, 'over_positive_pairs': ov_pos_c, 'bad_union': bad_u,
                          'frob': frob, 'ov_frob': ov_frob,
                          'dg_hist': {str(kk): v for kk, v in sorted(dg_hist.items())}})
    print('k=%d A=%3d d=%d phi=%3d c3=%3d univ=%d extra=%3d over=%d orbits=%d sizes=%s union=%d over_orb=%d over_pos=%d bad_u=%d time=%.1f' % (
        k, A, d, n, len(pairs), len(universal), len(extra), ov, len(orb_map), cat['orbit_size_hist'], len(union_map), ov_orb_c, ov_pos_c, bad_u, time.time() - T0), flush=True)
summary = {'cells': 6, 'total_extra': sum(s['extra'] for s in summary_cells),
           'total_over': sum(s['over'] for s in summary_cells), 'over_rows_count': len(over_rows_all),
           'over_rows': over_rows_all, 'cells_detail': summary_cells, 'elapsed': round(time.time() - T0, 2)}
data = {'schema': 't2172.family59/1', 'cells': cells, 'exception_catalogs': cats, 'summary': summary}
raw = json.dumps(data, separators=(',', ':')).encode('utf-8')
z = lzma.compress(raw, preset=9); b85 = base64.b85encode(z)
open('data_family59_2172.json.lzma.b85', 'wb').write(b85)
open('data_family59_2172.slim.json', 'wb').write(raw)
print('raw', len(raw), 'lzma', len(z), 'b85', len(b85), 'sha_raw', hashlib.sha256(raw).hexdigest(), 'sha_b85', hashlib.sha256(b85).hexdigest())
