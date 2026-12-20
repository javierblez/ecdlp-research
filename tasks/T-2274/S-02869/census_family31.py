#!/usr/bin/env python3
# T-2274 producer: p=31, A=960k (k=1..2) family from primitive root (31,960); exact
# R=(31^12*3175950751^2)^K=(31^6*3175950751)^(2K) for all 60 over-lift actual pairs via reps.
import base64, collections, hashlib, json, lzma, math, time
from base2128 import (Field, find_irreducible, find_primitive_root, prime_divs, cyclotomic, gcd_deg,
                      lift_root_ext, order_mod, resultant_actual, vp, xpows_mod_phi)

P = 31; SQRT_R = P ** 6 * 3175950751; BASE_R = SQRT_R ** 2; T0 = time.time()
cells = []; cats = {}; over_rows_all = []
for k in range(1, 3):
    A = 960 * k; d = order_mod(P, A); phi = cyclotomic(A); n = len(phi) - 1; K = n // 256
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
    universal = [(A // 3, A // 3), (2 * A // 3, 2 * A // 3)]
    extra = [x for x in pairs if x not in universal]
    g2, pows2 = lift_root_ext(F, g, A, P); p2 = P * P
    lf_map = {}
    for (a, b) in extra:
        lo = pows2[a + b]; lb = pows2[b]
        lf_map[(a, b)] = all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d))
    flagged = set(x for x in extra if lf_map[x])
    units = [u for u in range(1, A) if math.gcd(u, A) == 1]
    orb_map = {}
    for (a, b) in extra:
        orb = frozenset((u * a % A, u * b % A) for u in units); orb_map.setdefault(orb, []).append((a, b))
    over_orbs = {orb: acts for orb, acts in orb_map.items() if any(x in flagged for x in acts)}
    over_actual = set(x for orb, acts in over_orbs.items() for x in acts)
    rep_RV = {}; target_R = BASE_R ** K
    for orb, acts in over_orbs.items():
        a0, b0 = acts[0]
        R0 = resultant_actual(phi, xp, a0, b0); v0 = vp(R0, P) if R0 != 0 else None
        dg0 = gcd_deg(phi, a0, b0, P)
        assert R0 == target_R and v0 == 12 * K and dg0 == 10 * K, (k, a0, b0, R0, target_R, v0, dg0)
        for x in acts: rep_RV[x] = (R0, v0)
    rows = []; ov = 0; dg_hist = collections.Counter()
    for (a, b) in extra:
        dg = gcd_deg(phi, a, b, P); dg_hist[dg] += 1
        if (a, b) in over_actual:
            R, v = rep_RV[(a, b)]
            assert dg == 10 * K and v == 12 * K
            ov += 1; over_rows_all.append([k, A, P, a, b, dg, 1 if lf_map[(a, b)] else 0, v, str(R)])
            rows.append([a, b, dg, 1 if lf_map[(a, b)] else 0, 1, str(R), v])
        else:
            rows.append([a, b, dg, 1 if lf_map[(a, b)] else 0, 0, None, None])
    union_map = {}; orbits_out = []; ov_pos = 0; bad_u = 0
    for orb, acts in sorted(orb_map.items(), key=lambda kv: (len(kv[0]), sorted(kv[1]))):
        has_ov = orb in over_orbs
        if has_ov: ov_pos += len(orb)
        a0, b0 = acts[0]
        for u in units:
            aa = u * a0 % A; bb = u * b0 % A
            if (aa, bb) in union_map: continue
            union_map[(aa, bb)] = 1; vv = pow(u, -1, A)
            val = F.add(F.add(powg[(vv * (aa + bb)) % A], powg[(vv * bb) % A]), one)
            if val != zero: bad_u += 1
        orbits_out.append({'size': len(orb), 'actual': [list(x) for x in sorted(acts)],
                           'dgs': sorted(set(next(r[2] for r in rows if r[0] == x[0] and r[1] == x[1]) for x in acts)),
                           'over_lift': [list(x) for x in sorted(acts) if x in over_actual], 'has_over': has_ov})
    osh = collections.Counter(len(o) for o in orb_map); ish = collections.Counter(len(v) for v in orb_map.values())
    frob = all(((P * a) % A, (P * b) % A) in set(extra) for (a, b) in extra)
    ov_frob = all(((P * a) % A, (P * b) % A) in over_actual for (a, b) in over_actual)
    cat = {'k': k, 'A': A, 'p': P, 'd': d, 'K': K, 'base_R': str(BASE_R), 'g2': g2,
           'num_orbits': len(orb_map), 'union_size': len(union_map),
           'orbit_size_hist': {str(kk): v for kk, v in sorted(osh.items())},
           'intersection_hist': {str(kk): v for kk, v in sorted(ish.items())},
           'orbits': orbits_out, 'over_orbits': len(over_orbs), 'over_positive_pairs': ov_pos,
           'over_actual': len(over_actual), 'flagged': len(flagged), 'bad_union': bad_u}
    cats[str(k)] = cat
    cells.append({'k': k, 'A': A, 'p': P, 'd': d, 'K': K, 'mod': mod, 'g': g, 'c2': c2, 'c3': len(pairs),
                  'univ': len(universal), 'extra': len(extra), 'over': ov, 'frob': frob, 'ov_frob': ov_frob,
                  'extra_rows': rows, 'dg_extra_hist': {str(kk): v for kk, v in sorted(dg_hist.items())}})
    print('k=%d A=%4d d=%d K=%d phi=%3d c3=%3d univ=%d extra=%3d over=%d flagged=%d orbits=%d sizes=%s ish=%s union=%d over_orb=%d over_pos=%d bad_u=%d frob=%s time=%.1f' % (
        k, A, d, K, n, len(pairs), len(universal), len(extra), ov, len(flagged), len(orb_map), cat['orbit_size_hist'],
        cat['intersection_hist'], len(union_map), len(over_orbs), ov_pos, bad_u, frob, time.time() - T0), flush=True)
summary = {'cells': 2, 'total_extra': sum(c['extra'] for c in cells), 'total_over': sum(c['over'] for c in cells),
           'over_rows_count': len(over_rows_all), 'over_rows': over_rows_all, 'base_R': str(BASE_R),
           'sqrt_R': str(SQRT_R), 'cofactor': '3175950751', 'elapsed': round(time.time() - T0, 2)}
data = {'schema': 't2274.family31/1', 'cells': cells, 'exception_catalogs': cats, 'summary': summary}
raw = json.dumps(data, separators=(',', ':')).encode('utf-8')
z = lzma.compress(raw, preset=9); b85 = base64.b85encode(z)
open('data_family31_2274.json.lzma.b85', 'wb').write(b85)
open('data_family31_2274.slim.json', 'wb').write(raw)
print('raw', len(raw), 'lzma', len(z), 'b85', len(b85), 'sha_raw', hashlib.sha256(raw).hexdigest(), 'sha_b85', hashlib.sha256(b85).hexdigest())
print('base_R', BASE_R, 'sqrt', SQRT_R)
