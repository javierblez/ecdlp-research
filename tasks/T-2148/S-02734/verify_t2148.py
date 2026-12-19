#!/usr/bin/env python3
# T-2148 stdlib verifier (own code; uses own base2128 helper; no peer code executed):
# degrees d in {7,8,9,10}, A in [3,200], primes p in [5,200], p not|A, ord_A(p)=d.
# Certifies Rabin moduli, roots/mu_A, close2/close3 pairs, Hensel g2 for exception cells,
# exact integer resultants / v_p for all 417 extra pairs, zero over-lift, gcd histograms,
# Frobenius closure and all pre-registered counts/lists.
import base64, collections, json, lzma, math, os, sys, time
from base2128 import (Field, cyclotomic, gcd_deg, lift_root_ext, order_mod, pgcd, ptrim,
                      poly_pow_mod, prime_divs, resultant_actual, vp, xpows_mod_phi)

DS = [7, 8, 9, 10]
HERE = os.path.dirname(os.path.abspath(__file__))
def openp(name):
    for p in (name, os.path.join(HERE, name)):
        if os.path.exists(p): return p
    raise FileNotFoundError(name)

PRED = {
 7: {'cells': 82, 'primes': 27, 'c3': 99, 'univ': 30, 'extra': 69, 'dg': {7: 57, 14: 9, 28: 3},
     'exc': [(49,43),(98,29),(98,43),(98,127),(147,43),(147,127),(174,7),(196,29),(196,113)]},
 8: {'cells': 204, 'primes': 41, 'c3': 270, 'univ': 120, 'extra': 150, 'dg': {8: 114, 16: 33, 32: 3},
     'exc': [(32,5),(64,7),(96,5),(96,13),(119,43),(128,17),(128,47),(153,19),(160,11),(160,61),(192,7),(192,23),(192,41),(192,73)]},
 9: {'cells': 158, 'primes': 34, 'c3': 209, 'univ': 146, 'extra': 63, 'dg': {9: 51, 18: 12},
     'exc': [(54,7),(76,5),(81,19),(108,13),(133,43),(135,31),(152,17),(162,19),(162,37),(162,73),(189,43)]},
 10: {'cells': 430, 'primes': 41, 'c3': 469, 'univ': 334, 'extra': 135, 'dg': {10: 105, 20: 30},
      'exc': [(66,7),(75,11),(88,5),(88,17),(99,19),(100,11),(100,31),(132,5),(132,7),(132,13),(150,11),(154,29),(154,127),(175,29),(176,7),(176,17),(198,19),(198,73),(200,11),(200,31),(200,61)]},
}

def is_irreducible_d(m, p, d):
    if len(m) != d + 1 or m[-1] % p != 1: return False
    if poly_pow_mod([0, 1], p ** d, m, p) != [0, 1]: return False
    for q in prime_divs(d):
        w = poly_pow_mod([0, 1], p ** (d // q), m, p)
        diff = [x % p for x in w] + [0] * max(0, 2 - len(w))
        diff[1] = (diff[1] - 1) % p
        if len(pgcd(m, ptrim(diff), p)) - 1 != 0: return False
    return True

def rmul_p2(a, b, m, p2, d):
    from base2128 import poly_mod_mul
    return poly_mod_mul(a, b, m, p2, d)

def rpow_p2(a, e, m, p2, d):
    r = [1] + [0] * (d - 1); b = a[:]
    while e:
        if e & 1: r = rmul_p2(r, b, m, p2, d)
        b = rmul_p2(b, b, m, p2, d); e >>= 1
    return r

def f_lift_ok(pows, a, b, p2, d):
    lo = pows[a + b]; lb = pows[b]
    return all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d))

def main():
    t0 = time.time()
    raw = json.loads(lzma.decompress(base64.b85decode(open(openp('data_d710_2148.json.lzma.b85'), 'rb').read())).decode('utf-8'))
    assert raw.get('schema') == 't2148.d710/1'
    cells = raw['cells']; cats = raw['exception_catalogs']
    PR = [p for p in range(5, 201) if all(p % q for q in range(2, math.isqrt(p) + 1))]
    exp_by_d = {d: [(A, p) for A in range(3, 201) for p in PR if A % p != 0 and order_mod(p, A) == d] for d in DS}
    PHI = {A: cyclotomic(A) for A in range(3, 201)}
    XP = {}
    def getphi(A):
        if A not in XP: XP[A] = xpows_mod_phi(PHI[A], 4 * A + 5)
        return PHI[A], XP[A]
    stats = {d: dict(cells=0, primes=set(), c3=0, univ=0, extra=0, over=0, eq=0, under=0,
                     exc=[], dg=collections.Counter(), frob_exc=0, mod_ok=0, root_ok=0, inv_ok=0,
                     cl_ok=0, c2_ok=0, pairs_ok=0, g2_ok=0, ship_g2_ok=0) for d in DS}
    bad = 0; zero_ok = 0; over_rows = []
    by_d_shipped = {d: [] for d in DS}
    for c in cells:
        d = c['d']; A = c['A']; p = c['p']; m = c['m']; g = c['g']; phi = PHI[A]
        st = stats[d]; st['cells'] += 1; st['primes'].add(p); by_d_shipped[d].append((A, p))
        if is_irreducible_d(m, p, d): st['mod_ok'] += 1
        else: bad += 1
        F = Field(p, d, m); one = F.one(); zero = F.zero(); neg1 = F.neg(one)
        powg = [one]
        for _ in range(1, A): powg.append(F.mul(powg[-1], g))
        ok_root = (F.mul(powg[A - 1], g) == one and len(set(tuple(v) for v in powg)) == A and
                   all(powg[A // q] != one for q in prime_divs(A)))
        if ok_root: st['root_ok'] += 1
        else: bad += 1
        pos = {tuple(v): a for a, v in enumerate(powg)}
        if all(F.mul(powg[a], powg[(A - a) % A]) == one for a in range(A)): st['inv_ok'] += 1
        else: bad += 1
        cl_ok = True
        for b in (1, A - 1):
            pb = powg[b]
            for a in range(A):
                if F.mul(powg[a], pb) != powg[(a + b) % A]: cl_ok = False; break
            if not cl_ok: break
        if cl_ok: st['cl_ok'] += 1
        else: bad += 1
        mi = pos.get(tuple(neg1))
        minus_ok = (mi == (A // 2 if A % 2 == 0 else None))
        if not minus_ok: bad += 1
        c2 = 0
        if A % 2 == 0:
            a2 = A // 2
            if F.mul(powg[a2], powg[a2]) == one and F.add(one, powg[a2]) == zero: c2 = 1
        if c2 == c['c2'] == (1 if A % 2 == 0 else 0) and minus_ok: st['c2_ok'] += 1
        else: bad += 1
        # enumerate close3 pairs via batch inversion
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
        extra = [x for x in pairs if x not in universal]
        ship_rows = sorted(c['extra_rows'], key=lambda r: (r[0], r[1]))
        ship_extra = [(r[0], r[1]) for r in ship_rows]
        pair_bad = 0
        if extra != ship_extra or len(pairs) != c['c3'] or len(universal) != c['univ'] or len(extra) != c['extra']:
            pair_bad += 1
        if pair_bad == 0: st['pairs_ok'] += 1
        st['c3'] += len(pairs); st['univ'] += len(universal); st['extra'] += len(extra)
        dg_extra = collections.Counter()
        ov_c = 0
        g2 = None; pows2 = None; p2 = p * p
        if extra:
            g2, pows2 = lift_root_ext(F, g, A, p)
            if all(g2[i] % p == g[i] % p for i in range(d)) and rpow_p2(g2, A, m, p2, d) == [1] + [0] * (d - 1):
                st['g2_ok'] += 1
            else: pair_bad += 1
            key = '%d_%d_%d' % (d, A, p)
            if key not in cats: pair_bad += 1
            else:
                cat = cats[key]
                if (cat['d'], cat['A'], cat['p']) != (d, A, p): pair_bad += 1
                if list(cat['g2']) == g2 and rpow_p2(cat['g2'], A, m, p2, d) == [1] + [0] * (d - 1) and all(cat['g2'][i] % p == g[i] for i in range(d)):
                    st['ship_g2_ok'] += 1
                else: pair_bad += 1
        for r in ship_rows:
            a, b, dg_s, lf_s, ov_s, R_s, v_s = r
            dg = gcd_deg(phi, a, b, p)
            if dg != dg_s: pair_bad += 1
            lf = f_lift_ok(pows2, a, b, p2, d) if extra else False
            if bool(lf_s) != lf: pair_bad += 1
            phi_x, xp = getphi(A)
            R = resultant_actual(phi_x, xp, a, b)
            v = vp(R, p) if R != 0 else None
            if R != R_s or v != v_s: pair_bad += 1
            if R == 0 or v is None: st['under'] += 1
            elif v == dg: st['eq'] += 1
            elif v > dg:
                st['over'] += 1; ov_c += 1; over_rows.append([d, A, p, a, b, dg, v])
            else: st['under'] += 1
            if bool(ov_s) != (v is not None and v > dg): pair_bad += 1
            if lf != (v is not None and v > dg): pair_bad += 1
            dg_extra[dg] += 1; st['dg'][dg] += 1
        if ov_c != c['over']: pair_bad += 1
        if {int(k): v for k, v in c['dg_extra_hist'].items()} != dict(dg_extra): pair_bad += 1
        eset = set(extra)
        frob = all(((p * a) % A, (p * b) % A) in eset for (a, b) in extra)
        if bool(c['frob']) != frob: pair_bad += 1
        if extra:
            st['exc'].append((A, p))
            if frob: st['frob_exc'] += 1
        if pair_bad: bad += pair_bad
    checks = {}
    for d in DS:
        st = stats[d]; pr = PRED[d]; exc_sorted = sorted(st['exc'])
        checks['d%d_cells_primes_c2' % d] = (st['cells'] == pr['cells'] and len(st['primes']) == pr['primes'] and
                                              sorted(by_d_shipped[d]) == sorted(exp_by_d[d]) and
                                              st['mod_ok'] == st['root_ok'] == st['inv_ok'] == st['cl_ok'] == st['c2_ok'] == st['cells'] and
                                              st['pairs_ok'] == st['cells'])
        checks['d%d_counts' % d] = (st['c3'] == pr['c3'] and st['univ'] == pr['univ'] and st['extra'] == pr['extra'] and
                                     sum(1 for c in cells if c['d'] == d and c['A'] % 3 == 0) == pr['univ'] // 2)
        checks['d%d_exceptions_hist_frob' % d] = (exc_sorted == pr['exc'] and len(exc_sorted) == len(pr['exc']) and
                                                  dict(st['dg']) == pr['dg'] and st['frob_exc'] == len(pr['exc']) and
                                                  st['g2_ok'] == len(pr['exc']) and st['ship_g2_ok'] == len(pr['exc']))
    comb = dict(cells=sum(stats[d]['cells'] for d in DS), c3=sum(stats[d]['c3'] for d in DS),
                univ=sum(stats[d]['univ'] for d in DS), extra=sum(stats[d]['extra'] for d in DS),
                over=sum(stats[d]['over'] for d in DS), eq=sum(stats[d]['eq'] for d in DS),
                under=sum(stats[d]['under'] for d in DS),
                exc=sum(len(stats[d]['exc']) for d in DS), frob_exc=sum(stats[d]['frob_exc'] for d in DS))
    checks['combined_874_1047_630_417_0'] = (comb['cells'] == 874 and comb['c3'] == 1047 and comb['univ'] == 630 and
                                              comb['extra'] == 417 and comb['over'] == 0 and comb['under'] == 0 and
                                              comb['eq'] == 417 and comb['exc'] == 55 and comb['frob_exc'] == 55)
    checks['zero_overlift_rows'] = len(over_rows) == 0
    checks['no_bad_checks'] = bad == 0
    ok = all(checks.values())
    verdict = 'supports' if ok else 'refutes'
    def sdict(d): return {str(k): v for k, v in sorted(d.items())}
    per_d = {}
    for d in DS:
        st = stats[d]
        per_d[str(d)] = {'cells': st['cells'], 'primes': len(st['primes']), 'c3': st['c3'], 'univ': st['univ'],
                         'extra': st['extra'], 'over': st['over'], 'eq': st['eq'], 'under': st['under'],
                         'exception_count': len(st['exc']), 'exception_cells': [[a, p] for a, p in sorted(st['exc'])],
                         'dg_extra_hist': sdict(st['dg']), 'frobenius_closed': st['frob_exc'],
                         'g2_ok': st['g2_ok'], 'ship_g2_match': st['ship_g2_ok']}
    final = {
        'task': 'T-2148', 'ok': ok, 'verdict': verdict, 'degrees': DS,
        'cells': comb['cells'], 'close3_total': comb['c3'], 'universal': comb['univ'], 'extra': comb['extra'],
        'eq': comb['eq'], 'overlift': comb['over'], 'under_or_zero_extra': comb['under'],
        'overlift_rows': over_rows[:3], 'exception_count': comb['exc'], 'frobenius_closed': comb['frob_exc'],
        'exact_resultants_checked': comb['extra'], 'per_degree': per_d, 'checks': checks,
        'verifier_seconds': round(time.time() - t0, 2),
    }
    print('T-2148 verifier: d7-10 cells=%d c3=%d univ=%d extra=%d over=%d exc=%d frob=%d bad=%d verdict=%s' % (
        comb['cells'], comb['c3'], comb['univ'], comb['extra'], comb['over'], comb['exc'], comb['frob_exc'], bad, verdict))
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        for d in DS: final['per_degree'][str(d)].pop('exception_cells', None)
        final.pop('checks', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
