#!/usr/bin/env python3
# Degree-6 non-split (ord_A(p)=6) census exploration: all A in [3,200], primes p in [5,200], p not| A.
import json, math, random, time, collections
from base2128 import (Field, find_irreducible, prime_divs, cyclotomic, gcd_deg, lift_root_ext, order_mod)

PR = [p for p in range(5, 201) if all(p % d for d in range(2, math.isqrt(p) + 1))]

def order_mod6(p, A):
    if math.gcd(p, A) != 1: return None
    if pow(p, 6, A) == 1 and pow(p, 3, A) != 1 and pow(p, 2, A) != 1:
        return 6
    return None

def find_prim_root_d(F, A, seed):
    p = F.p; d = F.d; q = p ** d
    rng = random.Random(seed); qs = prime_divs(A); E = (q - 1) // A
    while True:
        h = [rng.randrange(p) for _ in range(d)]
        if all(x == 0 for x in h): continue
        g = F.pow(h, E)
        if all(x == 0 for x in g): continue
        if F.pow(g, A) != F.one(): continue
        if all(F.pow(g, A // t) != F.one() for t in qs): return g

def main():
    t0 = time.time()
    cells_meta = [(A, p) for A in range(3, 201) for p in PR if order_mod6(p, A) == 6]
    print('degree-6 cells', len(cells_meta), 'unique primes', len(set(p for A, p in cells_meta)), 'elapsed', round(time.time() - t0, 2), flush=True)
    out = {'cells': [], 'exception_catalogs': {}}
    tot_c3 = tot_univ = tot_extra = tot_over = 0; dg_hist = collections.Counter(); exc = []; frob_ok = 0
    orbit_hit = 0; orb_sizes = collections.Counter(); inter_hist = collections.Counter(); union_total = 0
    lift_cells = 0
    for ci, (A, p) in enumerate(cells_meta):
        phi = cyclotomic(A); n = len(phi) - 1
        m = find_irreducible(p, 6, 1000003 * A + p + 6)
        F = Field(p, 6, m)
        g = find_prim_root_d(F, A, 2000003 * A + p)
        powg = [F.one()]
        for _ in range(1, A): powg.append(F.mul(powg[-1], g))
        pos = {tuple(v): a for a, v in enumerate(powg)}
        assert len(pos) == A
        one = F.one(); zero = F.zero()
        # verify g^A=1 and exact order via divisibility already; root exact
        assert F.mul(powg[A - 1], g) == one
        # close2
        c2 = 0
        if A % 2 == 0:
            a2 = A // 2
            if F.mul(powg[a2], powg[a2]) == one and F.add(one, powg[a2]) == zero: c2 = 1
        assert c2 == (1 if A % 2 == 0 else 0)
        # close3 pairs via lookup
        pairs = []
        for a in range(A):
            den = F.add(powg[a], one)
            if den == zero: continue
            val = F.neg(F.inv(den)); b = pos.get(tuple(val))
            if b is not None: pairs.append((a, b))
        pairs.sort()
        universal = [(A // 3, A // 3), (2 * A // 3, 2 * A // 3)] if A % 3 == 0 else []
        if universal:
            assert all(q in pairs for q in universal), (A, p)
        extra = [q for q in pairs if q not in universal]
        # base pair rows (without lift)
        rows = []
        for (a, b) in pairs:
            is_u = (a, b) in universal
            dg = gcd_deg(phi, a, b, p)
            rows.append([a, b, dg, 0, 1 if is_u else 0])
        # Hensel lift only if extra pairs exist
        if extra:
            lift_cells += 1
            g2, pows2 = lift_root_ext(F, g, A, p); p2 = p * p
            for r in rows:
                if r[4]: continue
                a, b = r[0], r[1]
                lo = pows2[a + b]; lb = pows2[b]
                lf = all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(6))
                r[3] = 1 if lf else 0
                r[2] = gcd_deg(phi, a, b, p)
        else:
            g2 = None
        # also need dg for extra computed above (done in row loop)
        dg_extra = collections.Counter()
        ov = 0; ov_list = []
        for r in rows:
            if r[4]:
                assert r[2] == n, (A, p, r)
            else:
                dg_extra[r[2]] += 1
                if r[3]:
                    ov += 1; ov_list.append(r)
        dg_hist.update(dg_extra)
        tot_c3 += len(pairs); tot_univ += len(universal); tot_extra += len(extra); tot_over += ov
        eset = set(extra)
        frob = all(((p * a) % A, (p * b) % A) in eset for (a, b) in extra)
        if extra:
            exc.append((A, p))
            if frob: frob_ok += 1
            units = [u for u in range(1, A) if math.gcd(u, A) == 1]
            orb_map = {}
            for (a, b) in extra:
                orb = frozenset((u * a % A, u * b % A) for u in units)
                orb_map.setdefault(orb, []).append((a, b))
            union = set()
            for orb in orb_map: union |= set(orb)
            for o in orb_map:
                orb_sizes[len(o)] += 1; orbit_hit += 1; union_total += len(o)
            for v in orb_map.values(): inter_hist[len(v)] += 1
            out['exception_catalogs']['%d_%d' % (A, p)] = dict(
                A=A, p=p, g2=g2, num_orbits=len(orb_map), union_size=len(union),
                orbit_size_hist={str(k): v for k, v in collections.Counter(len(o) for o in orb_map).items()},
                intersection_hist={str(k): v for k, v in collections.Counter(len(v) for v in orb_map.values()).items()},
                orbits=[dict(size=len(orb), actual=[list(x) for x in sorted(acts)], dgs=sorted(set(r[2] for r in rows if (r[0], r[1]) in acts))) for orb, acts in sorted(orb_map.items(), key=lambda kv: (len(kv[0]), sorted(kv[1])))],
                over_pairs=[r[:5] for r in ov_list])
        out['cells'].append(dict(A=A, p=p, m=m, g=g, c2=c2, c3=len(pairs), univ=len(universal), extra=len(extra),
                                 over=ov, frob=frob, pairs=rows, dg_extra_hist={str(k): v for k, v in sorted(dg_extra.items())}))
        if ci % 50 == 0 or ov or len(extra) >= 10:
            print('cell %3d/%d A=%3d p=%3d c3=%3d univ=%d extra=%3d over=%d frob=%s' % (
                ci + 1, len(cells_meta), A, p, len(pairs), len(universal), len(extra), ov, frob), flush=True)
    out['summary'] = dict(cells=len(cells_meta), primes=len(set(p for A, p in cells_meta)), total_c3=tot_c3,
                          universal=tot_univ, extra=tot_extra, over=tot_over, lift_cells=lift_cells,
                          dg_hist={str(k): v for k, v in sorted(dg_hist.items())}, exception_cells=sorted(exc),
                          frob_ok=frob_ok, orbit_hit=orbit_hit, orbit_size_hist={str(k): v for k, v in sorted(orb_sizes.items())},
                          intersection_hist={str(k): v for k, v in sorted(inter_hist.items())}, union_total=union_total,
                          elapsed=round(time.time() - t0, 2))
    json.dump(out, open('explore_d6_out.json', 'w'), separators=(',', ':'))
    print('SUMMARY', json.dumps(out['summary']))

if __name__ == '__main__':
    main()
