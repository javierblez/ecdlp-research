#!/usr/bin/env python3
# T-2148 degree 7-10 non-split over-lift census producer: all A in [3,200], primes p in [5,200],
# p not|A, ord_A(p)=d for d in {7,8,9,10}; exact resultants/v_p for all extra pairs; compact pack.
import base64, collections, hashlib, json, lzma, math, time
from base2128 import (Field, find_irreducible, find_primitive_root, prime_divs, cyclotomic, gcd_deg,
                      lift_root_ext, order_mod, resultant_actual, vp, xpows_mod_phi)

DS = [7, 8, 9, 10]; AMAX = 200; PMAX = 200
T0 = time.time()
PR = [p for p in range(5, PMAX + 1) if all(p % q for q in range(2, math.isqrt(p) + 1))]
cells = []; cats = {}; PHI = {}; XP = {}
def getphi(A):
    if A not in PHI:
        PHI[A] = cyclotomic(A); XP[A] = xpows_mod_phi(PHI[A], 4 * A + 5)
    return PHI[A], XP[A]
per_deg = {d: dict(cells=0, primes=set(), c3=0, univ=0, extra=0, over=0, eq=0, under=0,
                    exception=[], dg=collections.Counter(), frob=0, exc_frob=0) for d in DS}
over_rows = []
for d in DS:
    meta = [(A, p) for A in range(3, AMAX + 1) for p in PR if A % p != 0 and order_mod(p, A) == d]
    print('d=%d cells=%d primes=%d' % (d, len(meta), len(set(p for A, p in meta))), flush=True)
    for ci, (A, p) in enumerate(meta):
        phi, xp = getphi(A); n = len(phi) - 1
        m = find_irreducible(p, d, 1000003 * A + p + d)
        F = Field(p, d, m)
        g = find_primitive_root(F, A, 2000003 * A + p)
        one = F.one(); zero = F.zero()
        powg = [one]
        for _ in range(1, A): powg.append(F.mul(powg[-1], g))
        assert F.mul(powg[A - 1], g) == one
        pos = {tuple(v): a for a, v in enumerate(powg)}
        assert len(pos) == A
        c2 = 0
        if A % 2 == 0:
            a2 = A // 2
            if F.mul(powg[a2], powg[a2]) == one and F.add(one, powg[a2]) == zero: c2 = 1
        assert c2 == (1 if A % 2 == 0 else 0)
        # close3 pairs via batch inversion of (g^a + 1)
        idx_nz = []; vals_nz = []
        for a in range(A):
            den = F.add(powg[a], one)
            if den != zero: idx_nz.append(a); vals_nz.append(den)
        pref = [one]
        for v in vals_nz: pref.append(F.mul(pref[-1], v))
        cur = F.inv(pref[-1]); invs = [None] * len(vals_nz)
        for k in range(len(vals_nz) - 1, -1, -1):
            invs[k] = F.mul(cur, pref[k]); cur = F.mul(cur, vals_nz[k])
        pairs = []
        for a, iv in zip(idx_nz, invs):
            b = pos.get(tuple(F.neg(iv)))
            if b is not None: pairs.append((a, b))
        pairs.sort()
        universal = [(A // 3, A // 3), (2 * A // 3, 2 * A // 3)] if A % 3 == 0 else []
        if universal: assert all(x in pairs for x in universal), (A, p)
        extra = [x for x in pairs if x not in universal]
        rows = []; dg_extra = collections.Counter(); ov = 0; exc_for_bad = 0
        g2 = None
        if extra:
            g2, pows2 = lift_root_ext(F, g, A, p); p2 = p * p
            cats['%d_%d_%d' % (d, A, p)] = {'d': d, 'A': A, 'p': p, 'g2': g2}
        for (a, b) in extra:
            dg = gcd_deg(phi, a, b, p)
            if extra:
                lo = pows2[a + b]; lb = pows2[b]
                lf = all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d))
            else: lf = False
            R = resultant_actual(phi, xp, a, b)
            v = vp(R, p) if R != 0 else None
            over = 1 if (v is not None and v > dg) else 0
            if over:
                ov += 1; over_rows.append([d, A, p, a, b, dg, 1 if lf else 0, v])
            rows.append([a, b, dg, 1 if lf else 0, over, R, v])
            dg_extra[dg] += 1
            if R == 0 or v is None: per_deg[d]['under'] += 1
            elif v == dg: per_deg[d]['eq'] += 1
            elif v < dg: per_deg[d]['under'] += 1
        eset = set(extra)
        frob = all(((p * a) % A, (p * b) % A) in eset for (a, b) in extra)
        pd = per_deg[d]
        pd['cells'] += 1; pd['primes'].add(p); pd['c3'] += len(pairs); pd['univ'] += len(universal)
        pd['extra'] += len(extra); pd['over'] += ov; pd['dg'].update(dg_extra)
        if extra:
            pd['exception'].append([A, p])
            if frob: pd['exc_frob'] += 1
        if frob: pd['frob'] += 1
        cells.append({'d': d, 'A': A, 'p': p, 'm': m, 'g': g, 'c2': c2, 'c3': len(pairs),
                      'univ': len(universal), 'extra': len(extra), 'over': ov, 'frob': frob,
                      'extra_rows': rows, 'dg_extra_hist': {str(k): v for k, v in sorted(dg_extra.items())}})
        if ci % 100 == 0 or ov:
            print('  d=%d cell %d/%d A=%d p=%d c3=%d extra=%d over=%d' % (d, ci + 1, len(meta), A, p, len(pairs), len(extra), ov), flush=True)
summary = {}
for d in DS:
    pd = per_deg[d]
    summary[str(d)] = {'cells': pd['cells'], 'primes': len(pd['primes']), 'c3': pd['c3'], 'univ': pd['univ'],
                       'extra': pd['extra'], 'over': pd['over'], 'eq': pd['eq'], 'under': pd['under'],
                       'exception_count': len(pd['exception']),
                       'exception_cells': sorted(pd['exception']),
                       'dg_hist': {str(k): v for k, v in sorted(pd['dg'].items())},
                       'frob_exception': pd['exc_frob']}
summary['combined'] = {
    'cells': sum(per_deg[d]['cells'] for d in DS), 'c3': sum(per_deg[d]['c3'] for d in DS),
    'univ': sum(per_deg[d]['univ'] for d in DS), 'extra': sum(per_deg[d]['extra'] for d in DS),
    'over': sum(per_deg[d]['over'] for d in DS), 'eq': sum(per_deg[d]['eq'] for d in DS),
    'under': sum(per_deg[d]['under'] for d in DS),
    'exception_count': sum(len(per_deg[d]['exception']) for d in DS),
    'frob_exception': sum(per_deg[d]['exc_frob'] for d in DS),
    'over_rows': over_rows, 'elapsed': round(time.time() - T0, 2),
}
data = {'schema': 't2148.d710/1', 'cells': cells, 'exception_catalogs': cats, 'summary': summary}
raw = json.dumps(data, separators=(',', ':')).encode('utf-8')
z = lzma.compress(raw, preset=9); b85 = base64.b85encode(z)
open('data_d710_2148.json.lzma.b85', 'wb').write(b85)
open('data_d710_2148.slim.json', 'wb').write(raw)
print('raw', len(raw), 'lzma', len(z), 'b85', len(b85))
print('summary', json.dumps({k: v for k, v in summary.items() if k != 'combined' or True})[:3000])
print('sha_raw', hashlib.sha256(raw).hexdigest(), 'sha_b85', hashlib.sha256(b85).hexdigest())
