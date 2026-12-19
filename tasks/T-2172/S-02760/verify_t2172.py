#!/usr/bin/env python3
# T-2172 stdlib verifier (own code; uses own base2128 helper; no peer code executed):
# p=59, A=116k (k=1..6): certifies moduli/roots/mu_A/close2/close3 pairs, Hensel g2, lift flags
# for all 552 extra pairs, exact R/v_59 for all 72 over-lift pairs, orbit invariance proof of no
# other over-lift, Frobenius closure, U_A orbits and positive-gcd orbit unions.
import base64, collections, json, lzma, math, os, sys, time
from base2128 import (Field, cyclotomic, gcd_deg, lift_root_ext, order_mod, pgcd, ptrim,
                      poly_pow_mod, prime_divs, resultant_actual, vp, xpows_mod_phi)

HERE = os.path.dirname(os.path.abspath(__file__))
def openp(name):
    for p in (name, os.path.join(HERE, name)):
        if os.path.exists(p): return p
    raise FileNotFoundError(name)

PRED_D = [2, 2, 2, 4, 2, 2]
PRED_PHI = [56, 112, 112, 224, 224, 224]
PRED_C3 = [57, 63, 77, 63, 129, 167]
PRED_UNIV = [0, 0, 2, 0, 0, 2]
PRED_EXTRA = [57, 63, 75, 63, 129, 165]
PRED_OVER_DG = [2, 4, 4, 8, 8, 8]
PRED_OVER_V = [4, 8, 8, 16, 16, 16]
PRED_ORB_N = [45, 48, 54, 48, 78, 96]
PRED_ORB_SIZES = [{28: 45}, {28: 45, 112: 3}, {28: 45, 112: 9}, {28: 45, 112: 3}, {28: 45, 112: 6, 224: 27}, {28: 45, 112: 12, 224: 39}]
PRED_INTER = [{1: 33, 2: 12}, {1: 33, 2: 15}, {1: 33, 2: 21}, {1: 33, 2: 15}, {1: 33, 2: 42, 4: 3}, {1: 33, 2: 60, 4: 3}]
PRED_UNION = [1260, 1596, 2268, 1596, 7980, 11340]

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

def main():
    t0 = time.time()
    raw = json.loads(lzma.decompress(base64.b85decode(open(openp('data_family59_2172.json.lzma.b85'), 'rb').read())).decode('utf-8'))
    assert raw.get('schema') == 't2172.family59/1'
    cells = raw['cells']; cats = raw['exception_catalogs']
    P = 59
    bad = 0; per_k = []
    tot_extra = tot_over = 0; exact_over_ok = g2_ok = ship_g2_ok = frob_ok = ov_frob_ok = 0
    union_bad_n = 0; flagged_total = 0; unflagged_total = 0; no_over_proof_ok = 0
    for c in cells:
        k = c['k']; A = c['A']; d = c['d']; mod = c['mod']; g = c['g']; phi = cyclotomic(A); n = len(phi) - 1
        xp = xpows_mod_phi(phi, 4 * A + 5)
        cell_bad = 0
        if (c['p'] != P or A != 116 * k or d != order_mod(P, A) or d != PRED_D[k - 1] or n != PRED_PHI[k - 1]):
            cell_bad += 1
        if not is_irreducible_d(mod, P, d): cell_bad += 1
        F = Field(P, d, mod); one = F.one(); zero = F.zero(); neg1 = F.neg(one)
        powg = [one]
        for _ in range(1, A): powg.append(F.mul(powg[-1], g))
        if not (F.mul(powg[A - 1], g) == one and len(set(tuple(v) for v in powg)) == A and
                all(powg[A // q] != one for q in prime_divs(A))): cell_bad += 1
        pos = {tuple(v): a for a, v in enumerate(powg)}
        if not all(F.mul(powg[a], powg[(A - a) % A]) == one for a in range(A)): cell_bad += 1
        cl_ok = True
        for b in (1, A - 1):
            pb = powg[b]
            for a in range(A):
                if F.mul(powg[a], pb) != powg[(a + b) % A]: cl_ok = False; break
            if not cl_ok: break
        if not cl_ok: cell_bad += 1
        if pos.get(tuple(neg1)) != A // 2: cell_bad += 1
        a2 = A // 2
        c2 = 1 if (F.mul(powg[a2], powg[a2]) == one and F.add(one, powg[a2]) == zero) else 0
        if c2 != 1 or c['c2'] != 1: cell_bad += 1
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
        extra = [x for x in pairs if x not in universal]
        ship_rows = sorted(c['extra_rows'], key=lambda r: (r[0], r[1]))
        if extra != [(r[0], r[1]) for r in ship_rows] or len(pairs) != c['c3'] or c['univ'] != len(universal) or c['extra'] != len(extra):
            cell_bad += 1
        if (len(pairs) != PRED_C3[k - 1] or len(universal) != PRED_UNIV[k - 1] or len(extra) != PRED_EXTRA[k - 1]):
            cell_bad += 1
        if sorted(universal) != sorted([(A // 3, A // 3), (2 * A // 3, 2 * A // 3)] if A % 3 == 0 else []): cell_bad += 1
        # Hensel lift
        g2, pows2 = lift_root_ext(F, g, A, P); p2 = P * P
        if all(g2[i] % P == g[i] % P for i in range(d)) and rpow_p2(g2, A, mod, p2, d) == [1] + [0] * (d - 1):
            g2_ok += 1
        else: cell_bad += 1
        cat = cats.get(str(k), None)
        if cat is None or (cat['k'], cat['A'], cat['p'], cat['d']) != (k, A, P, d): cell_bad += 1
        else:
            if list(cat['g2']) == g2 and rpow_p2(cat['g2'], A, mod, p2, d) == [1] + [0] * (d - 1) and all(cat['g2'][i] % P == g[i] for i in range(d)):
                ship_g2_ok += 1
            else: cell_bad += 1
        # compute lift flags for all extra pairs
        lf_map = {}
        for (a, b) in extra:
            lo = pows2[a + b]; lb = pows2[b]
            lf_map[(a, b)] = all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(d))
        flagged = set(x for x in extra if lf_map[x])
        flagged_total += len(flagged)
        # orbits & over-orbit membership
        units = [u for u in range(1, A) if math.gcd(u, A) == 1]
        orb_map = {}
        for (a, b) in extra:
            orb = frozenset((u * a % A, u * b % A) for u in units)
            orb_map.setdefault(orb, []).append((a, b))
        over_orbs = {orb: acts for orb, acts in orb_map.items() if any(x in flagged for x in acts)}
        over_actual = set(x for orb, acts in over_orbs.items() for x in acts)
        # flagged-orbit proof: no unflagged actual pair lies in an over-lift orbit
        if flagged == over_actual and len(over_actual) == 12 and all(len(acts) == 1 for acts in over_orbs.values()):
            no_over_proof_ok += 1
        else:
            cell_bad += 1
        # rows: exact R/v for flagged over pairs; unflagged flags/dg and theorem v=dg
        ov = 0; ov_ok = True; dg_hist = collections.Counter(); unflagged_here = 0; dg_map = {}
        rowmap = {(r[0], r[1]): r for r in ship_rows}
        for (a, b) in extra:
            r = rowmap[(a, b)]
            a_, b_, dg_s, lf_s, ov_s, R_s, v_s = r
            dg = gcd_deg(phi, a, b, P); dg_hist[dg] += 1; dg_map[(a, b)] = dg
            if dg != dg_s or bool(lf_s) != lf_map[(a, b)]: cell_bad += 1
            if (a, b) in over_actual:
                R = resultant_actual(phi, xp, a, b); v = vp(R, P) if R != 0 else None
                if not (ov_s == 1 and R == R_s and v == v_s and dg == PRED_OVER_DG[k - 1] and v == 2 * dg and R == P ** v):
                    ov_ok = False
                ov += 1
            else:
                unflagged_here += 1
                if ov_s != 0 or R_s is not None or v_s is not None: cell_bad += 1
        unflagged_total += unflagged_here
        if ov != 12 or not ov_ok: cell_bad += 1
        else: exact_over_ok += 1
        if ov != c['over']: cell_bad += 1
        if {int(kk): v for kk, v in c['dg_extra_hist'].items()} != dict(dg_hist): cell_bad += 1
        tot_extra += len(extra); tot_over += ov
        # Frobenius closure
        eset = set(extra)
        frob = all(((P * a) % A, (P * b) % A) in eset for (a, b) in extra)
        ovfrob = all(((P * a) % A, (P * b) % A) in over_actual for (a, b) in over_actual)
        if not frob or not c['frob']: cell_bad += 1
        if frob: frob_ok += 1
        if not ovfrob or not c['ov_frob']: cell_bad += 1
        if ovfrob: ov_frob_ok += 1
        # union direct field check
        bad_u = 0; union_map = {}
        for orb, acts in orb_map.items():
            a0, b0 = acts[0]
            for u in units:
                aa = u * a0 % A; bb = u * b0 % A
                if (aa, bb) in union_map: continue
                union_map[(aa, bb)] = 1
                vv = pow(u, -1, A)
                val = F.add(F.add(powg[(vv * (aa + bb)) % A], powg[(vv * bb) % A]), one)
                if val != zero: bad_u += 1
        union_bad_n += bad_u
        if bad_u != 0 or len(union_map) != cat['union_size']: cell_bad += 1
        # orbit catalogs
        ours = sorted((len(orb), tuple(sorted(acts)), tuple(sorted(set(dg_map[x] for x in acts))),
                       tuple(sorted(x for x in acts if x in over_actual)), any(x in over_actual for x in acts))
                      for orb, acts in orb_map.items())
        theirs = sorted((o['size'], tuple(sorted(tuple(x) for x in o['actual'])), tuple(sorted(o['dgs'])),
                         tuple(sorted(tuple(x) for x in o['over_lift'])), bool(o['has_over'])) for o in cat['orbits'])
        if ours != theirs: cell_bad += 1
        osh = {int(kk): v for kk, v in cat['orbit_size_hist'].items()}
        ish = {int(kk): v for kk, v in cat['intersection_hist'].items()}
        if len(orb_map) != PRED_ORB_N[k - 1] or osh != PRED_ORB_SIZES[k - 1] or ish != PRED_INTER[k - 1]: cell_bad += 1
        if osh != dict(collections.Counter(len(o) for o in orb_map)) or ish != dict(collections.Counter(len(v) for v in orb_map.values())): cell_bad += 1
        if cat['union_size'] != PRED_UNION[k - 1] or cat['over_orbits'] != 12 or cat['over_positive_pairs'] != 336: cell_bad += 1
        ov_orb_c = len(over_orbs); ov_pos_c = sum(len(orb) for orb in over_orbs)
        if ov_orb_c != 12 or ov_pos_c != 336: cell_bad += 1
        bad += cell_bad
        per_k.append({'k': k, 'A': A, 'd': d, 'phi': n, 'c3': len(pairs), 'univ': len(universal),
                      'extra': len(extra), 'over': ov, 'over_dg': PRED_OVER_DG[k - 1], 'over_v': PRED_OVER_V[k - 1],
                      'over_R_ok': ov_ok, 'flagged': len(flagged), 'over_actual': len(over_actual),
                      'orbits': len(orb_map), 'sizes': {str(kk): v for kk, v in sorted(osh.items())},
                      'union': len(union_map), 'over_orbits': ov_orb_c, 'over_positive': ov_pos_c,
                      'frob': frob, 'ov_frob': ovfrob, 'bad': cell_bad})
    checks = {
        'cells_6_extra_552_over_72': len(cells) == 6 and tot_extra == 552 and tot_over == 72,
        'per_cell_structures_counts': all(x['bad'] == 0 for x in per_k),
        'over_exact_R_59pow_v_6_cells': exact_over_ok == 6,
        'flagged_12_per_cell_72_total': flagged_total == 72,
        'flagged_orbit_proof_no_other_overlift': no_over_proof_ok == 6 and unflagged_total == 480,
        'g2_ok_6_ship_6': g2_ok == 6 and ship_g2_ok == 6,
        'frobenius_closed_6_over_closed_6': frob_ok == 6 and ov_frob_ok == 6,
        'union_positive_gcd_bad0': union_bad_n == 0,
        'no_bad_checks': bad == 0,
    }
    ok = all(checks.values())
    verdict = 'supports' if ok else 'refutes'
    final = {'task': 'T-2172', 'ok': ok, 'verdict': verdict, 'cells': len(cells), 'extra': tot_extra,
             'overlift': tot_over, 'unflagged_v_eq_dg_implied': unflagged_total,
             'exact_resultants_over_pairs': tot_over, 'per_k': per_k, 'checks': checks,
             'verifier_seconds': round(time.time() - t0, 2)}
    print('T-2172 verifier: cells=%d extra=%d over=%d flagged=%d unflagged=%d g2=%d shipg2=%d frob=%d union_bad=%d bad=%d verdict=%s' % (
        len(cells), tot_extra, tot_over, flagged_total, unflagged_total, g2_ok, ship_g2_ok, frob_ok, union_bad_n, bad, verdict))
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('checks', None); line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
