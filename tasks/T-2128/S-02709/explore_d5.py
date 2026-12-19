#!/usr/bin/env python3
# T-2128 exploration: degree-5 non-split (ord_A(p)=5) census, actual close2/close3 pairs,
# Hensel lift g2 mod p^2, over-lift flags, gcd-degree histograms, Frobenius closure, U_A orbits.
import json, math, random, time, collections
from base2128 import (Field, find_irreducible, find_primitive_root, prime_divs, cyclotomic,
                      gcd_deg, lift_root_ext, pgcd, ptrim, pdivmod)

def primes_5_200():
    return [p for p in range(5, 201) if all(p % d for d in range(2, math.isqrt(p) + 1))]

PR = primes_5_200()

def order_mod5(p, A):
    # ord_A(p)=5 iff p^5=1 mod A and p != 1 mod A (5 prime) and gcd(p,A)=1
    if math.gcd(p, A) != 1: return None
    if pow(p, 5, A) == 1 and p % A != 1:
        return 5
    return None

def find_prim_root_d5(F, A, seed):
    p = F.p; d = F.d; q = p ** d
    rng = random.Random(seed); qs = prime_divs(A); E = (q - 1) // A
    tries = 0
    while True:
        tries += 1
        h = [rng.randrange(p) for _ in range(d)]
        if all(x == 0 for x in h): continue
        g = F.pow(h, E)
        if all(x == 0 for x in g): continue
        if F.pow(g, A) != F.one(): continue
        if all(F.pow(g, A // t) != F.one() for t in qs): return g, tries

def main():
    t0 = time.time()
    cells_meta = []
    for A in range(3, 201):
        for p in PR:
            if order_mod5(p, A) == 5:
                cells_meta.append((A, p))
    print('degree-5 cells', len(cells_meta), 'unique primes', len(set(p for A, p in cells_meta)), sorted(set(p for A, p in cells_meta)))
    print('fraction', len(cells_meta) / 166.0, 'elapsed', round(time.time() - t0, 2))
    # check predicted exception list presence
    pred_cells = [(44,5),(25,11),(50,11),(50,31),(75,31),(110,31),(150,31),(165,31),(198,37),(100,41),(200,41),(143,53),(100,61),(150,61),(175,71),(125,101),(187,103),(125,151)]
    print('pred exception cells are d5 cells:', all(c in cells_meta for c in pred_cells), len(pred_cells))
    out = {'cells': [], 't0': t0}
    tot_c3 = 0; tot_univ = 0; tot_extra = 0; tot_over = 0
    dg_hist = collections.Counter(); exc_list = []; orbit_sizes = collections.Counter(); inter_hist = collections.Counter(); orb_hit_total = 0; union_total = 0; frob_ok = 0; cat_details = {}
    for ci, (A, p) in enumerate(cells_meta):
        phi = cyclotomic(A); n = len(phi) - 1
        # deterministic modulus candidate; search by seed dependent on A,p
        m = None
        for salt in range(200):
            cand = find_irreducible(p, 5, 1000003 * A + p + salt)
            m = cand; break
        F = Field(p, 5, m)
        g, tries = find_prim_root_d5(F, A, 2000003 * A + p)
        # powg
        powg = [F.one()]
        for _ in range(1, A): powg.append(F.mul(powg[-1], g))
        pos = {tuple(v): a for a, v in enumerate(powg)}
        assert len(pos) == A
        one = F.one(); neg1 = F.neg(one)
        # -1 in mu_A iff 2|A
        minus_idx = pos.get(tuple(neg1))
        has_m1 = minus_idx is not None
        assert has_m1 == (A % 2 == 0)
        # closure/inverses checks
        inv_ok = all(F.mul(powg[a], powg[(A - a) % A]) == one for a in range(A))
        closure_ok = all(F.mul(powg[a], powg[b]) == powg[(a + b) % A] for a in range(A) for b in (0, 1, (A - 1) % A))
        # close2 count: unique pair (A/2,A/2) iff 2|A
        c2 = 0; c2_pairs = []
        if A % 2 == 0:
            a = A // 2
            if powg[(a + a) % A] == one and F.add(one, powg[a]) == F.zero():
                c2 = 1; c2_pairs.append((a, a))
        assert c2 == (1 if A % 2 == 0 else 0)
        # close3 actual pairs via lookup
        pairs = []
        for a in range(A):
            den = F.add(powg[a], one)
            if den == F.zero(): continue
            val = F.neg(F.inv(den)); b = pos.get(tuple(val))
            if b is not None: pairs.append((a, b))
        pairs.sort()
        universal = []
        if A % 3 == 0:
            universal = [(A // 3, A // 3), (2 * A // 3, 2 * A // 3)]
        extra = [q for q in pairs if q not in universal]
        # verify universal all present, and zero-resultant handled
        if universal:
            assert all(q in pairs for q in universal), (A, p, universal, pairs)
        # Hensel lift g2 mod p^2
        g2, pows2 = lift_root_ext(F, g, A, p)
        p2 = p * p
        # verify g2 mod p == g and g2^A == 1 mod p^2
        assert all(g2[i] % p == g[i] % p for i in range(5))
        # f(g2) check helper
        def lift_flag(a, b):
            lo = pows2[a + b]; lb = pows2[b]
            return all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(5))
        # actual pair rows
        pair_rows = []
        for (a, b) in pairs:
            dg = gcd_deg(phi, a, b, p)
            lf = lift_flag(a, b)
            is_univ = (a, b) in universal
            if not is_univ:
                dg_hist[dg] += 1
                if lf: tot_over += 1
            else:
                assert dg == n, (A, p, a, b, dg, n)
                assert lf, (A, p, a, b, 'universal lift false')
            pair_rows.append(dict(a=a, b=b, dg=dg, lift=bool(lf), univ=is_univ))
        extra_pairs = [(r['a'], r['b']) for r in pair_rows if not r['univ']]
        extra_ov = [r for r in pair_rows if not r['univ'] and r['lift']]
        # Frobenius closure of extra set
        eset = set(extra_pairs)
        frob_closed = all(((p * a) % A, (p * b) % A) in eset for (a, b) in extra_pairs)
        # orbits for exception cells (or all with extra)
        cat = None
        if extra_pairs:
            exc_list.append((A, p)); frob_ok += 1 if frob_closed else 0
            units = [u for u in range(1, A) if math.gcd(u, A) == 1]
            orb_map = {}
            for (a, b) in extra_pairs:
                orb = frozenset((u * a % A, u * b % A) for u in units)
                orb_map.setdefault(orb, []).append((a, b))
            union = set()
            for orb in orb_map: union |= set(orb)
            # verify all union pairs have positive gcd
            bad_union = 0; dg_union_hist = collections.Counter()
            for (a, b) in union:
                dg = gcd_deg(phi, a, b, p)
                if dg <= 0: bad_union += 1
                dg_union_hist[dg] += 1
            # verify orbit-level over-lift flags
            orb_over = sum(1 for orb, acts in orb_map.items() if any(r['lift'] for r in pair_rows if (r['a'], r['b']) in acts))
            cat = dict(A=A, p=p, g2=g2, num_orbits=len(orb_map), union_size=len(union),
                       orbit_size_hist=dict(collections.Counter(len(o) for o in orb_map)),
                       intersection_hist=dict(collections.Counter(len(v) for v in orb_map.values())),
                       orbits=[dict(size=len(orb), actual=sorted(acts), dgs=sorted(set(r['dg'] for r in pair_rows if (r['a'], r['b']) in acts))) for orb, acts in sorted(orb_map.items(), key=lambda kv: (len(kv[0]), sorted(kv[1])))],
                       bad_union=bad_union, dg_union_hist=dict(dg_union_hist), orb_over=orb_over)
            for o in orb_map:
                orbit_sizes[len(o)] += 1; orb_hit_total += 1; union_total += len(o)
            for v in orb_map.values(): inter_hist[len(v)] += 1
            cat_details['%d_%d' % (A, p)] = cat
        cell = dict(A=A, p=p, d=5, modulus=m, root=g, g2=g2, c2=c2, c3=len(pairs), univ=len(universal),
                    extra=len(extra_pairs), over=len(extra_ov), lift_univ=all(r['lift'] for r in pair_rows if r['univ']),
                    frob_closed=frob_closed, inv_ok=inv_ok, closure_ok=closure_ok,
                    g2_ok=True, pairs=pair_rows,
                    dg_extra_hist=dict(collections.Counter(r['dg'] for r in pair_rows if not r['univ'])))
        out['cells'].append(cell)
        tot_c3 += len(pairs); tot_univ += len(universal); tot_extra += len(extra_pairs)
        if ci % 20 == 0 or extra_pairs:
            print('cell %3d/%d A=%3d p=%3d c2=%d c3=%3d univ=%d extra=%2d over=%d frob=%s orb=%s' % (
                ci + 1, len(cells_meta), A, p, c2, len(pairs), len(universal), len(extra_pairs), len(extra_ov), frob_closed,
                (cat['num_orbits'], cat['union_size']) if cat else None), flush=True)
    out['summary'] = dict(cells=len(cells_meta), total_c3=tot_c3, universal=tot_univ, extra=tot_extra, over=tot_over,
                          dg_hist=dict(dg_hist), exception_cells=sorted(exc_list), frob_ok=frob_ok,
                          orbit_hit_total=orb_hit_total, orbit_size_hist=dict(orbit_sizes), inter_hist=dict(inter_hist),
                          union_total=union_total, elapsed=round(time.time() - t0, 2))
    out['exception_catalogs'] = cat_details
    json.dump(out, open('explore_d5_out.json', 'w'), separators=(',', ':'))
    print('SUMMARY', json.dumps(out['summary']))
    print('catalogs keys', sorted(cat_details.keys()))
    print('pred exception cells set match:', sorted(exc_list) == sorted(pred_cells))

if __name__ == '__main__':
    main()
