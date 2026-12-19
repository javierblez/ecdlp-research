#!/usr/bin/env python3
# T-2138 stdlib verifier (own code; uses own base2128 helper, no peer code executed):
# certifies all 773 degree-6 non-split cells, sextic Rabin moduli, roots/mu_A, close2/close3 pairs,
# Hensel lifts g2 for the 67 exception cells, exact integer resultants / v_p for all 543 extra
# pairs, exact over-lift classification (6 at (180,11), R=11^12), Frobenius closure, U_A orbits
# and positive-gcd orbit unions, and compares every count/histogram with the pre-registered target.
import base64, collections, json, lzma, math, os, sys, time
from base2128 import (Field, cyclotomic, gcd_deg, lift_root_ext, pgcd, ptrim, poly_pow_mod,
                      prime_divs, resultant_actual, vp, xpows_mod_phi)

HERE = os.path.dirname(os.path.abspath(__file__))
def openp(name):
    for p in (name, os.path.join(HERE, name)):
        if os.path.exists(p): return p
    raise FileNotFoundError(name)

PRED_PRIMES = 43
PRED_EXC_COUNT = 67
PRED_OVER_ROWS = [[180, 11, 21, 30, 6, 1, 12], [180, 11, 30, 129, 6, 1, 12], [180, 11, 51, 150, 6, 1, 12],
                  [180, 11, 129, 21, 6, 1, 12], [180, 11, 150, 159, 6, 1, 12], [180, 11, 159, 51, 6, 1, 12]]
PRED_DG = {6: 390, 12: 138, 18: 6, 24: 6, 36: 3}
PRED_ORB_SIZES = {2: 27, 4: 69, 6: 57, 8: 93, 10: 42, 12: 15, 16: 39, 18: 10, 20: 9, 22: 6, 24: 6, 30: 10, 36: 7, 42: 4, 60: 2}
PRED_INTER = {1: 285, 2: 87, 3: 20, 6: 4}

def is_irreducible6(m, p):
    if len(m) != 7 or m[-1] % p != 1: return False
    if poly_pow_mod([0, 1], p ** 6, m, p) != [0, 1]: return False
    for e in (p ** 3, p ** 2):
        w = poly_pow_mod([0, 1], e, m, p)
        diff = [x % p for x in w] + [0] * max(0, 2 - len(w))
        diff[1] = (diff[1] - 1) % p
        if len(pgcd(m, ptrim(diff), p)) - 1 != 0: return False
    return True

def rmul_p2(a, b, m, p2):
    from base2128 import poly_mod_mul
    return poly_mod_mul(a, b, m, p2, 6)

def rpow_p2(a, e, m, p2):
    r = [1, 0, 0, 0, 0, 0]; b = a[:]
    while e:
        if e & 1: r = rmul_p2(r, b, m, p2)
        b = rmul_p2(b, b, m, p2); e >>= 1
    return r

def f_lift_ok(pows, a, b, p2):
    lo = pows[a + b]; lb = pows[b]
    return all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(6))

def main():
    t0 = time.time()
    raw = json.loads(lzma.decompress(base64.b85decode(open(openp('data_d6_2138.json.lzma.b85'), 'rb').read())).decode('utf-8'))
    assert raw.get('schema') == 't2138.d6/1'
    cells = raw['cells']; cats = raw['exception_catalogs']
    # independent enumeration of degree-6 cells
    PR = [p for p in range(5, 201) if all(p % d for d in range(2, math.isqrt(p) + 1))]
    exp_cells = [(A, p) for A in range(3, 201) for p in PR
                 if A % p != 0 and pow(p, 6, A) == 1 and pow(p, 3, A) != 1 and pow(p, 2, A) != 1]
    got_cells = [(c['A'], c['p']) for c in cells]
    PHI = {A: cyclotomic(A) for A in range(3, 201)}
    XP = {}
    def getphi(A):
        if A not in XP: XP[A] = xpows_mod_phi(PHI[A], 4 * A + 5)
        return PHI[A], XP[A]
    # counters
    mod_ok = root_ok = inv_ok_n = closure_ok = minus_ok = c2_ok = pairs_ok = 0
    g2_ok = ship_g2_ok = 0; bad = 0
    univ_total = extra_total = c3_total = 0; eq_n = over_n = under_n = 0
    dg_hist = collections.Counter(); over_rows = []; exc_found = []
    frob_ok = 0; orbit_hit = 0; orbit_sizes = collections.Counter(); inter_hist = collections.Counter()
    union_total = 0; bad_union = 0; over_orbits = 0; over_positive = 0
    for c in cells:
        A = c['A']; p = c['p']; m = c['m']; g = c['g']; phi = PHI[A]
        if is_irreducible6(m, p): mod_ok += 1
        else: bad += 1
        F = Field(p, 6, m)
        one = F.one(); zero = F.zero(); neg1 = F.neg(one)
        # root exact order A and power table
        powg = [one]
        ok_root = True
        for k in range(1, A):
            nxt = F.mul(powg[-1], g); powg.append(nxt)
        if not (F.mul(powg[-1], g) == one and len(set(tuple(v) for v in powg)) == A): ok_root = False
        if not all(powg[A // q] != one for q in prime_divs(A)): ok_root = False
        if ok_root: root_ok += 1
        else: bad += 1
        pos = {tuple(v): a for a, v in enumerate(powg)}
        # inverses and closure identity checks on deterministic sample (generator powers themselves certify closure)
        if all(F.mul(powg[a], powg[(A - a) % A]) == one for a in range(A)): inv_ok_n += 1
        else: bad += 1
        cl_ok = True
        for b in (1, A - 1):
            pb = powg[b]
            for a in range(A):
                if F.mul(powg[a], pb) != powg[(a + b) % A]: cl_ok = False; break
            if not cl_ok: break
        if cl_ok: closure_ok += 1
        else: bad += 1
        # -1 in mu_A iff 2|A
        mi = pos.get(tuple(neg1))
        if mi == (A // 2 if A % 2 == 0 else None): minus_ok += 1
        else: bad += 1
        # close2
        c2 = 0
        if A % 2 == 0:
            a2 = A // 2
            if F.mul(powg[a2], powg[a2]) == one and F.add(one, powg[a2]) == zero: c2 = 1
        if c2 == c['c2'] == (1 if A % 2 == 0 else 0): c2_ok += 1
        else: bad += 1
        # close3 pairs via batch inversion of (g^a + 1) in F_{p^6}
        idx_nz = []; vals_nz = []
        for a in range(A):
            den = F.add(powg[a], one)
            if den != zero:
                idx_nz.append(a); vals_nz.append(den)
        pref = [one]
        for v in vals_nz:
            pref.append(F.mul(pref[-1], v))
        cur = F.inv(pref[-1])
        invs_nz = [None] * len(vals_nz)
        for k in range(len(vals_nz) - 1, -1, -1):
            invs_nz[k] = F.mul(cur, pref[k])
            cur = F.mul(cur, vals_nz[k])
        pairs = []
        for a, iv in zip(idx_nz, invs_nz):
            val = F.neg(iv); b = pos.get(tuple(val))
            if b is not None: pairs.append((a, b))
        pairs.sort()
        ship_pairs = sorted((r[0], r[1]) for r in c['pairs'])
        if pairs == ship_pairs and len(pairs) == c['c3']: pairs_ok += 1
        else: bad += 1
        c3_total += len(pairs)
        universal = [(A // 3, A // 3), (2 * A // 3, 2 * A // 3)] if A % 3 == 0 else []
        rmap = {(r[0], r[1]): r for r in c['pairs']}
        extra = []; univ_rows = []; dg_extra = collections.Counter(); ov_c = 0; pair_bad = 0
        # Hensel lift for exception cells only
        g2 = None; pows2 = None
        extra_pairs_pre = [(a, b) for (a, b) in pairs if (a, b) not in universal]
        if extra_pairs_pre:
            g2, pows2 = lift_root_ext(F, g, A, p); p2 = p * p
            if all(g2[i] % p == g[i] % p for i in range(6)) and rpow_p2(g2, A, m, p2) == [1, 0, 0, 0, 0, 0]:
                g2_ok += 1
            else: pair_bad += 1; bad += 1
        for (a, b) in pairs:
            r = rmap[(a, b)]
            if len(r) != 8: pair_bad += 1; continue
            is_u = (a, b) in universal
            if bool(r[3]) != is_u: pair_bad += 1
            dg = gcd_deg(phi, a, b, p)
            if dg != r[2]: pair_bad += 1
            if is_u:
                univ_rows.append((a, b))
                if dg != len(phi) - 1 or r[7] is not None or r[4] != 0 or r[5] != 0 or r[6] != 0: pair_bad += 1
            else:
                extra.append((a, b)); dg_extra[dg] += 1; dg_hist[dg] += 1; extra_total += 1
                # exact resultant / valuation
                phi_x, xp = getphi(A)
                R = resultant_actual(phi_x, xp, a, b)
                v = vp(R, p) if R != 0 else None
                if R != r[6] or v != r[7]: pair_bad += 1
                if R == 0: under_n += 1
                else:
                    if v == dg: eq_n += 1
                    elif v > dg:
                        over_n += 1; ov_c += 1
                        over_rows.append([A, p, a, b, dg, r[4], v, R])
                    else: under_n += 1
                # lift flag from independent Hensel g2
                lf = f_lift_ok(pows2, a, b, p2)
                if bool(r[4]) != lf: pair_bad += 1
                if bool(r[5]) != (v is not None and v > dg): pair_bad += 1
                if bool(r[4]) != bool(r[5]): pair_bad += 1
        if c['univ'] != len(univ_rows) or c['extra'] != len(extra) or c['over'] != ov_c or c['c3'] != len(pairs): pair_bad += 1
        if sorted(univ_rows) != sorted(universal): pair_bad += 1
        if {int(k): v for k, v in c['dg_extra_hist'].items()} != dict(dg_extra): pair_bad += 1
        univ_total += len(univ_rows)
        # Frobenius closure of extra set
        eset = set(extra)
        frob = all(((p * a) % A, (p * b) % A) in eset for (a, b) in extra)
        if bool(c['frob']) != frob: pair_bad += 1
        if extra:
            exc_found.append((A, p))
            if frob: frob_ok += 1
            key = '%d_%d' % (A, p)
            if key not in cats:
                pair_bad += 1
            else:
                cat = cats[key]; phi_x, xp = getphi(A)
                if (cat['A'], cat['p']) != (A, p): pair_bad += 1
                if list(cat['g2']) == g2 and rpow_p2(cat['g2'], A, m, p2) == [1, 0, 0, 0, 0, 0] and all(cat['g2'][i] % p == g[i] for i in range(6)):
                    ship_g2_ok += 1
                else: pair_bad += 1
                units = [u for u in range(1, A) if math.gcd(u, A) == 1]
                orb_map = {}
                for (a, b) in extra:
                    orb = frozenset((u * a % A, u * b % A) for u in units)
                    orb_map.setdefault(orb, []).append((a, b))
                union = set()
                for orb in orb_map: union |= set(orb)
                if cat['num_orbits'] != len(orb_map) or cat['union_size'] != len(union): pair_bad += 1
                if {int(k): v for k, v in cat['orbit_size_hist'].items()} != dict(collections.Counter(len(o) for o in orb_map)): pair_bad += 1
                if {int(k): v for k, v in cat['intersection_hist'].items()} != dict(collections.Counter(len(v) for v in orb_map.values())): pair_bad += 1
                dgmap = {(r[0], r[1]): r[2] for r in c['pairs'] if not r[3]}
                overmap = {(r[0], r[1]): bool(r[5]) for r in c['pairs'] if not r[3]}
                ours = []; theirs = []
                ov_orb_c = 0; ov_pos_c = 0
                for orb, acts in orb_map.items():
                    dgs_o = sorted(set(dgmap[x] for x in acts))
                    ovs = sorted([list(x) for x in acts if overmap[x]])
                    has_ov = bool(ovs)
                    if has_ov: ov_orb_c += 1; ov_pos_c += len(orb)
                    ours.append((len(orb), tuple(sorted(acts)), tuple(dgs_o), tuple(map(tuple, ovs)), has_ov))
                for o in cat['orbits']:
                    theirs.append((o['size'], tuple(sorted(tuple(x) for x in o['actual'])), tuple(sorted(o['dgs'])),
                                   tuple(sorted(tuple(x) for x in o['over_lift'])), bool(o['has_over'])))
                if sorted(ours) != sorted(theirs): pair_bad += 1
                if cat['over_orbits'] != ov_orb_c or cat['over_positive_pairs'] != ov_pos_c: pair_bad += 1
                over_orbits += ov_orb_c; over_positive += ov_pos_c
                # every union pair has positive gcd; union dg histogram
                bu = 0; uhist = collections.Counter()
                for (a, b) in union:
                    dg = gcd_deg(phi_x, a, b, p)
                    if dg <= 0: bu += 1; bad_union += 1
                    uhist[dg] += 1
                if bu != cat['bad_union']: pair_bad += 1
                if {int(k): v for k, v in cat['dg_union_hist'].items()} != dict(uhist): pair_bad += 1
                for o in orb_map:
                    orbit_sizes[len(o)] += 1; orbit_hit += 1; union_total += len(o)
                for v in orb_map.values(): inter_hist[len(v)] += 1
        if pair_bad:
            bad += pair_bad
    over_no_R = [[r[0], r[1], r[2], r[3], r[4], r[5], r[6]] for r in over_rows]
    exc_sorted = sorted(exc_found)
    # checks against pre-registered target
    checks = {
        'cells_773_primes_43': len(cells) == 773 and len(set(p for A, p in exp_cells)) == PRED_PRIMES and sorted(got_cells) == sorted(exp_cells),
        'c2_ok_773': c2_ok == 773 and minus_ok == 773,
        'structural_checks_all': mod_ok == 773 and root_ok == 773 and inv_ok_n == 773 and closure_ok == 773 and pairs_ok == 773,
        'close3_1453': c3_total == 1453,
        'universal_910_455_cells': univ_total == 910 and sum(1 for c in cells if c['A'] % 3 == 0) == 455,
        'extra_543_exception_67': extra_total == 543 and len(exc_sorted) == PRED_EXC_COUNT,
        'exact_eq537_over6_under0': eq_n == 537 and over_n == 6 and under_n == 0,
        'overlift_rows_exact_6': over_no_R == PRED_OVER_ROWS,
        'overlift_R_11pow12_v12_eq_2dg': all(r[7] == 11 ** 12 and r[6] == 12 and r[4] == 6 and r[5] == 1 for r in over_rows),
        'dg_hist_exact': dict(dg_hist) == PRED_DG,
        'frobenius_closed_67': frob_ok == 67,
        'orbit_hit_396_sizes_exact': orbit_hit == 396 and dict(orbit_sizes) == PRED_ORB_SIZES,
        'actual_per_orbit_exact': dict(inter_hist) == PRED_INTER,
        'union_4116_bad0': union_total == 4116 and bad_union == 0,
        'overlift_orbits_3_positive48': over_orbits == 3 and over_positive == 48,
        'g2_ok_67_ship_match_67': g2_ok == PRED_EXC_COUNT and ship_g2_ok == PRED_EXC_COUNT,
        'no_bad_checks': bad == 0,
    }
    ok = all(checks.values())
    verdict = 'supports' if ok else 'refutes'
    def sdict(d): return {str(k): v for k, v in sorted(d.items())}
    primes_used = sorted(set(p for A, p in exp_cells))
    final = {
        'task': 'T-2138', 'ok': ok, 'verdict': verdict, 'cells': len(cells), 'primes': len(primes_used),
        'c2_ok': c2_ok, 'close3_total': c3_total, 'universal': univ_total, 'extra': extra_total,
        'eq': eq_n, 'overlift': over_n, 'under_or_zero_extra': under_n,
        'overlift_rows': [[r[0], r[1], r[2], r[3], r[4], r[5], r[6], str(r[7])] for r in over_rows],
        'overlift_cells': sorted(set((r[0], r[1]) for r in over_rows)),
        'overlift_R_is_11pow12': all(r[7] == 11 ** 12 for r in over_rows),
        'dg_extra_hist': sdict(dg_hist), 'exception_count': len(exc_sorted),
        'exception_cells': [[A, p] for A, p in exc_sorted],
        'frobenius_closed': frob_ok, 'orbit_hit_total': orbit_hit,
        'orbit_size_hist': sdict(orbit_sizes), 'actual_per_orbit_hist': sdict(inter_hist),
        'positive_pairs': union_total, 'bad_union': bad_union,
        'overlift_orbits': over_orbits, 'overlift_positive_pairs': over_positive,
        'exact_resultants_checked': extra_total, 'g2_ok': g2_ok, 'ship_g2_match': ship_g2_ok,
        'checks': checks, 'verifier_seconds': round(time.time() - t0, 2),
    }
    print('T-2138 verifier: cells=%d primes=%d c2=%d c3=%d univ=%d extra=%d eq=%d over=%d under=%d exc=%d frob=%d orbits=%d union=%d over_orb=%d over_pos=%d bad=%d verdict=%s' % (
        len(cells), len(primes_used), c2_ok, c3_total, univ_total, extra_total, eq_n, over_n, under_n, len(exc_sorted), frob_ok, orbit_hit, union_total, over_orbits, over_positive, bad, verdict))
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('checks', None); final.pop('exception_cells', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
