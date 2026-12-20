#!/usr/bin/env python3
# T-2274 stdlib verifier (own code; uses own base2128 helper; no peer code executed):
# p=31, A=960k (k=1..2): moduli/roots/mu_A, close2/close3, Hensel g2 & flags, exact R/v_31
# for over-lift orbits/pairs, orbit proof of no other over-lift, Frobenius, positive-gcd unions.
import base64, collections, json, lzma, math, os, sys, time
from base2128 import (Field, cyclotomic, gcd_deg, lift_root_ext, order_mod, pgcd, ptrim,
                      poly_pow_mod, prime_divs, resultant_actual, vp, xpows_mod_phi)

HERE = os.path.dirname(os.path.abspath(__file__))
def openp(name):
    for p in (name, os.path.join(HERE, name)):
        if os.path.exists(p): return p
    raise FileNotFoundError(name)

BASE_R = 7944889193807342968891145727174653761
PRED_D = [2, 4]
PRED_C2 = [1, 1]
PRED_K = [1, 2]
PRED_PHI = [256, 512]
PRED_C3 = [959, 959]
PRED_EXTRA = [957, 957]
PRED_DG = [10, 20]
PRED_V = [12, 24]
PRED_ORB_N = [471, 471]
PRED_ORB_SIZES = [{4: 3, 8: 24, 16: 6, 64: 45, 128: 96, 256: 297}, {4: 3, 8: 24, 16: 6, 64: 45, 128: 96, 256: 297}]
PRED_INTER = [{1: 27, 2: 435, 4: 3, 6: 3, 10: 3}, {1: 27, 2: 435, 4: 3, 6: 3, 10: 3}]
PRED_UNION = [91500, 91500]
P = 31

def is_irreducible_d(m, p, d):
    if len(m) != d + 1 or m[-1] % p != 1: return False
    if poly_pow_mod([0, 1], p ** d, m, p) != [0, 1]: return False
    for q in prime_divs(d):
        w = poly_pow_mod([0, 1], p ** (d // q), m, p)
        diff = [x % p for x in w] + [0] * max(0, 2 - len(w)); diff[1] = (diff[1] - 1) % p
        if len(pgcd(m, ptrim(diff), p)) - 1 != 0: return False
    return True

def rpow_p2(a, e, m, p2, d):
    from base2128 import poly_mod_mul
    def rmul(x, y): return poly_mod_mul(x, y, m, p2, d)
    r = [1] + [0] * (d - 1); b = a[:]
    while e:
        if e & 1: r = rmul(r, b)
        b = rmul(b, b); e >>= 1
    return r

def main():
    t0 = time.time()
    raw = json.loads(lzma.decompress(base64.b85decode(open(openp('data_family31_2274.json.lzma.b85'), 'rb').read())).decode('utf-8'))
    assert raw.get('schema') == 't2274.family31/1'
    cells = raw['cells']; cats = raw['exception_catalogs']; bad = 0; per_k = []
    tot_extra = tot_over = 0; exact_over_ok = g2_ok = ship_g2_ok = frob_ok = ov_frob_ok = orb_ok = 0
    flagged_total = other_total = union_bad_n = 0
    for c in cells:
        k = c['k']; A = c['A']; d = c['d']; mod = c['mod']; g = c['g']; phi = cyclotomic(A); n = len(phi) - 1
        xp = xpows_mod_phi(phi, 4 * A + 5); cb = 0
        if (c['p'] != P or A != 960 * k or d != order_mod(P, A) or d != PRED_D[k - 1] or n != PRED_PHI[k - 1] or c['K'] != PRED_K[k - 1]): cb += 1
        if not is_irreducible_d(mod, P, d): cb += 1
        F = Field(P, d, mod); one = F.one(); zero = F.zero(); neg1 = F.neg(one)
        powg = [one]
        for _ in range(1, A): powg.append(F.mul(powg[-1], g))
        if not (F.mul(powg[A - 1], g) == one and len(set(tuple(v) for v in powg)) == A and all(powg[A // q] != one for q in prime_divs(A))): cb += 1
        pos = {tuple(v): a for a, v in enumerate(powg)}
        if not all(F.mul(powg[a], powg[(A - a) % A]) == one for a in range(A)): cb += 1
        cl = True
        for b in (1, A - 1):
            pb = powg[b]
            for a in range(A):
                if F.mul(powg[a], pb) != powg[(a + b) % A]: cl = False; break
            if not cl: break
        if not cl: cb += 1
        if pos.get(tuple(neg1)) != A // 2: cb += 1
        a2 = A // 2
        c2 = 1 if (F.mul(powg[a2], powg[a2]) == one and F.add(one, powg[a2]) == zero) else 0
        if c2 != 1 or c['c2'] != 1: cb += 1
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
        ship = sorted(c['extra_rows'], key=lambda r: (r[0], r[1]))
        if extra != [(r[0], r[1]) for r in ship] or len(pairs) != c['c3'] or c['univ'] != 2 or c['extra'] != len(extra): cb += 1
        if len(pairs) != PRED_C3[k - 1] or len(extra) != PRED_EXTRA[k - 1]: cb += 1
        g2, pows2 = lift_root_ext(F, g, A, P); p2 = P * P
        if all(g2[i] % P == g[i] % P for i in range(d)) and rpow_p2(g2, A, mod, p2, d) == [1] + [0] * (d - 1): g2_ok += 1
        else: cb += 1
        cat = cats.get(str(k), None)
        if cat is None or (cat['k'], cat['A'], cat['p'], cat['d'], cat['K']) != (k, A, P, d, PRED_K[k - 1]): cb += 1
        else:
            if list(cat['g2']) == g2 and rpow_p2(cat['g2'], A, mod, p2, d) == [1] + [0] * (d - 1) and all(cat['g2'][i] % P == g[i] for i in range(d)): ship_g2_ok += 1
            else: cb += 1
        lf_map = {}
        for (a, b) in extra:
            lo = pows2[a + b]; lb = pows2[b]
            lf_map[(a, b)] = all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d))
        flagged = set(x for x in extra if lf_map[x]); flagged_total += len(flagged)
        units = [u for u in range(1, A) if math.gcd(u, A) == 1]
        orb_map = {}
        for (a, b) in extra:
            orb = frozenset((u * a % A, u * b % A) for u in units); orb_map.setdefault(orb, []).append((a, b))
        over_orbs = {orb: acts for orb, acts in orb_map.items() if any(x in flagged for x in acts)}
        over_actual = set(x for orb, acts in over_orbs.items() for x in acts)
        if len(over_orbs) == 3 and all(len(o) == 256 and len(acts) == 10 for o, acts in over_orbs.items()) and len(over_actual) == 30: orb_ok += 1
        else: cb += 1
        rep_RV = {}; rep_ok = True; target_R = BASE_R ** PRED_K[k - 1]
        for orb, acts in over_orbs.items():
            a0, b0 = acts[0]
            R0 = resultant_actual(phi, xp, a0, b0); v0 = vp(R0, P) if R0 != 0 else None; dg0 = gcd_deg(phi, a0, b0, P)
            if not (R0 == target_R and v0 == PRED_V[k - 1] and dg0 == PRED_DG[k - 1]): rep_ok = False
            for x in acts: rep_RV[x] = (R0, v0)
        rowmap = {(r[0], r[1]): r for r in ship}; dg_hist = collections.Counter(); dg_map = {}
        ov = 0; ov_ok = rep_ok; other_here = 0
        for (a, b) in extra:
            r = rowmap[(a, b)]; dg = gcd_deg(phi, a, b, P); dg_hist[dg] += 1; dg_map[(a, b)] = dg
            if dg != r[2] or bool(r[3]) != lf_map[(a, b)]: cb += 1
            if (a, b) in over_actual:
                R0, v0 = rep_RV[(a, b)]
                if not (r[4] == 1 and str(R0) == r[5] and v0 == r[6] and dg == PRED_DG[k - 1] and v0 == PRED_V[k - 1]): ov_ok = False
                ov += 1
            else:
                other_here += 1
                if r[4] != 0 or r[5] is not None or r[6] is not None: cb += 1
        other_total += other_here
        if ov != 30 or not ov_ok: cb += 1
        else: exact_over_ok += 1
        if ov != c['over'] or {int(kk): v for kk, v in c['dg_extra_hist'].items()} != dict(dg_hist): cb += 1
        tot_extra += len(extra); tot_over += ov
        es = set(extra)
        frob = all(((P * a) % A, (P * b) % A) in es for (a, b) in extra)
        ovfrob = all(((P * a) % A, (P * b) % A) in over_actual for (a, b) in over_actual)
        if not frob or not c['frob']: cb += 1
        if frob: frob_ok += 1
        if not ovfrob or not c['ov_frob']: cb += 1
        if ovfrob: ov_frob_ok += 1
        union_map = {}; bad_u = 0
        for orb, acts in orb_map.items():
            a0, b0 = acts[0]
            for u in units:
                aa = u * a0 % A; bb = u * b0 % A
                if (aa, bb) in union_map: continue
                union_map[(aa, bb)] = 1; vv = pow(u, -1, A)
                val = F.add(F.add(powg[(vv * (aa + bb)) % A], powg[(vv * bb) % A]), one)
                if val != zero: bad_u += 1
        union_bad_n += bad_u
        if bad_u != 0 or len(union_map) != cat['union_size']: cb += 1
        ours = sorted((len(orb), tuple(sorted(acts)), tuple(sorted(set(dg_map[x] for x in acts))), tuple(sorted(x for x in acts if x in over_actual)), any(x in over_actual for x in acts)) for orb, acts in orb_map.items())
        theirs = sorted((o['size'], tuple(sorted(tuple(x) for x in o['actual'])), tuple(sorted(o['dgs'])), tuple(sorted(tuple(x) for x in o['over_lift'])), bool(o['has_over'])) for o in cat['orbits'])
        if ours != theirs: cb += 1
        osh = {int(kk): v for kk, v in cat['orbit_size_hist'].items()}; ish = {int(kk): v for kk, v in cat['intersection_hist'].items()}
        ov_orb_c = len(over_orbs); ov_pos_c = sum(len(o) for o in over_orbs)
        if (len(orb_map) != PRED_ORB_N[k - 1] or osh != PRED_ORB_SIZES[k - 1] or ish != PRED_INTER[k - 1] or len(union_map) != PRED_UNION[k - 1] or cat['over_orbits'] != 3 or cat['over_positive_pairs'] != 768 or ov_orb_c != 3 or ov_pos_c != 768): cb += 1
        bad += cb
        per_k.append({'k': k, 'A': A, 'd': d, 'K': PRED_K[k - 1], 'phi': n, 'c3': len(pairs), 'extra': len(extra), 'over': ov, 'over_dg': PRED_DG[k - 1], 'over_v': PRED_V[k - 1], 'over_R_ok': ov_ok, 'flagged': len(flagged), 'over_actual': len(over_actual), 'orbits': len(orb_map), 'sizes': {str(kk): v for kk, v in sorted(osh.items())}, 'intersections': {str(kk): v for kk, v in sorted(ish.items())}, 'union': len(union_map), 'over_orbits': ov_orb_c, 'over_positive': ov_pos_c, 'frob': frob, 'ov_frob': ovfrob, 'bad': cb})
    checks = {
        'cells_2_extra_1914_over_60': len(cells) == 2 and tot_extra == 1914 and tot_over == 60,
        'per_cell_structures_counts': all(x['bad'] == 0 for x in per_k),
        'over_exact_R_base31_12_3175950751_2_powK_2_cells': exact_over_ok == 2,
        'flagged_6_per_cell_over_actual_30': flagged_total == 12 and other_total == 1854 and orb_ok == 2,
        'g2_ok_2_ship_2': g2_ok == 2 and ship_g2_ok == 2,
        'frobenius_closed_2_over_closed_2': frob_ok == 2 and ov_frob_ok == 2,
        'union_positive_gcd_bad0': union_bad_n == 0,
        'no_bad_checks': bad == 0,
    }
    ok = all(checks.values()); verdict = 'supports' if ok else 'refutes'
    final = {'task': 'T-2274', 'ok': ok, 'verdict': verdict, 'cells': len(cells), 'extra': tot_extra, 'overlift': tot_over, 'base_R': str(BASE_R), 'overlift_orbits_per_cell': 3, 'overlift_positive_per_cell': 768, 'flagged_local': flagged_total, 'other_extra_v_eq_dg': other_total, 'overlift_R_ok_pairs': tot_over, 'per_k': per_k, 'checks': checks, 'verifier_seconds': round(time.time() - t0, 2)}
    print('T-2274 verifier: cells=%d extra=%d over=%d flagged=%d other=%d g2=%d shipg2=%d frob=%d union_bad=%d bad=%d verdict=%s' % (
        len(cells), tot_extra, tot_over, flagged_total, other_total, g2_ok, ship_g2_ok, frob_ok, union_bad_n, bad, verdict))
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('checks', None); line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
