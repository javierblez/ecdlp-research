#!/usr/bin/env python3
# T-2114 stdlib verifier: independently rechecks from shipped data_t2114.json
# (1) all 129 (A,p) fields: 20 order A, irreducibility of shipped F_{p^d} moduli, exact order of roots,
#     mu_A closure/inverses, exhaustive actual close2/close3 pairs, counts;
# (2) every actual pair row: exact integer resultant (Bareiss), v_p, deg gcd mod p, Hensel lift mod p^2;
# (3) split/non-split over-lift flags, Hensel criterion, exact R=p^2, v=2, deg=1, simplicity;
# (4) orbit catalogs for (39,79),(58,59),(78,79), direct all-exponent positive pairs and reconciliations;
# (5) verdict flags. Fresh stdlib-only code; final stdout line JSON < 6 KB.
import json, math, random, time, collections
AS = [39, 58, 78]
PRIMES = [p for p in range(5, 201) if all(p % d for d in range(2, math.isqrt(p) + 1))]

def ptrim(a):
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a

def pdivmod(a, b, p):
    a = [x % p for x in a]; b = [x % p for x in b]; ptrim(a); ptrim(b)
    if len(a) < len(b): return [0], a
    q = [0] * (len(a) - len(b) + 1); inv = pow(b[-1], -1, p)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        k = len(a) - len(b); c = a[-1] * inv % p; q[k] = c
        if c:
            for j in range(len(b)): a[k + j] = (a[k + j] - c * b[j]) % p
        ptrim(a)
    return ptrim(q), a

def pgcd(a, b, p):
    a = [x % p for x in a]; b = [x % p for x in b]; ptrim(a); ptrim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = pdivmod(a, b, p); a, b = b, r
    return a

def pmul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: r[i + j] = (r[i + j] + x * y) % p
    return ptrim(r)

def order_mod(a, n):
    x = a % n; k = 1
    while x != 1:
        x = x * a % n; k += 1
    return k

def prime_divs(n):
    out = []; d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def cyclotomic(A):
    cache = {}
    def rec(n):
        if n in cache: return cache[n]
        poly = [0] * (n + 1); poly[0] = -1; poly[n] = 1
        for d in range(1, n):
            if n % d == 0:
                den = rec(d)
                q = [0] * (len(poly) - len(den) + 1)
                for k in range(len(poly) - len(den), -1, -1):
                    c = poly[k + len(den) - 1]; q[k] = c
                    if c:
                        for j in range(len(den)): poly[k + j] -= c * den[j]
                poly = ptrim(q)
        cache[n] = poly; return poly
    return rec(A)

def poly_mod_mul(a, b, m, mod, d):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: r[i + j] = (r[i + j] + x * y) % mod
    for k in range(len(r) - 1, d - 1, -1):
        c = r[k]
        if c:
            for j in range(d): r[k - d + j] = (r[k - d + j] - c * m[j]) % mod
    return (r + [0] * d)[:d]

def poly_pow_mod(a, e, m, p):
    r = [1]; b = ptrim([x % p for x in a])
    while e:
        if e & 1: r = poly_mod_mul(r, b, m, p, len(m) - 1)
        b = poly_mod_mul(b, b, m, p, len(m) - 1); e >>= 1
    return ptrim(r)

def is_irreducible(m, p, d):
    if len(m) != d + 1 or m[-1] % p != 1: return False
    qs = prime_divs(d); needed = set([d] + [d // q for q in qs]); cur = [0, 1]; vals = {}
    for i in range(1, d + 1):
        cur = poly_pow_mod(cur, p, m, p)
        if i in needed: vals[i] = cur
    if vals[d] != [0, 1]: return False
    for q in qs:
        v = vals[d // q]; n = max(len(v), 2); diff = [0] * n
        for k in range(n):
            av = v[k] if k < len(v) else 0; bv = 1 if k == 1 else 0
            diff[k] = (av - bv) % p
        if len(pgcd(m, ptrim(diff), p)) - 1 != 0: return False
    return True

class Field:
    def __init__(self, p, d, m):
        self.p = p; self.d = d; self.m = [x % p for x in m]
    def zero(self): return [0] * self.d
    def one(self): return [1] + [0] * (self.d - 1)
    def add(self, a, b): return [(x + y) % self.p for x, y in zip(a, b)]
    def neg(self, a): return [(-x) % self.p for x in a]
    def mul(self, a, b): return poly_mod_mul(a, b, self.m, self.p, self.d)
    def pow(self, a, e):
        r = self.one(); b = a[:]
        while e:
            if e & 1: r = self.mul(r, b)
            b = self.mul(b, b); e >>= 1
        return r
    def inv(self, a):
        p = self.p; d = self.d
        r0 = self.m[:]; r1 = [x % p for x in a]; ptrim(r0); ptrim(r1)
        if len(r1) == 1 and r1[0] == 0: raise ZeroDivisionError
        t0 = [0]; t1 = [1]
        while not (len(r1) == 1 and r1[0] == 0):
            q, r = pdivmod(r0, r1, p); r0, r1 = r1, r
            qt1 = pmul(q, t1, p); n = max(len(t0), len(qt1)); nt = [0] * n
            for i in range(n):
                x = t0[i] if i < len(t0) else 0; y = qt1[i] if i < len(qt1) else 0
                nt[i] = (x - y) % p
            t0, t1 = t1, ptrim(nt)
        invlc = pow(r0[-1], -1, p)
        return [((x * invlc) % p) for x in t0] + [0] * (d - len(t0))

def xpows_mod_phi(phi, kmax):
    n = len(phi) - 1; out = []; v = [0] * n; v[0] = 1; out.append(v)
    for _ in range(kmax):
        c = v[-1]; nv = [0] * n; nv[0] = -c * phi[0]
        for i in range(1, n): nv[i] = v[i - 1] - c * phi[i]
        v = nv; out.append(v)
    return out

def resultant_actual(phi, xp, a, b):
    n = len(phi) - 1; M = [[0] * n for _ in range(n)]
    for j in range(n):
        c1 = xp[j + a + b]; c2 = xp[j + b]; c0 = xp[j]
        for i in range(n): M[i][j] = c1[i] + c2[i] + c0[i]
    sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if M[i][k] != 0: sw = i; break
            if sw is None: return 0
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, n):
            Mik = M[i][k]
            for j in range(k + 1, n): M[i][j] = (M[i][j] * M[k][k] - Mik * M[k][j]) // prev
            M[i][k] = 0
        prev = M[k][k]
        if prev == 0: return 0
    return sign * M[n - 1][n - 1]

def vp(n, p):
    if n == 0: return None
    n = abs(n); v = 0
    while n % p == 0: n //= p; v += 1
    return v

def lift_root_modp2(A, r, p):
    rA = pow(r, A, p * p); t = ((1 - rA) // p) % p
    den = (A * pow(r, A - 1, p)) % p
    t = t * pow(den, -1, p) % p
    return r + t * p

def ext_lift(F, g, A, p):
    p2 = p * p; d = F.d; m = F.m
    def rmul(a, b): return poly_mod_mul(a, b, m, p2, d)
    def rpow(a, e):
        r = F.one(); b = a[:]
        while e:
            if e & 1: r = rmul(r, b)
            b = rmul(b, b); e >>= 1
        return r
    G = g[:]; h = rpow(G, A); h[0] = (h[0] - 1) % p2
    GAm1 = rpow(G, A - 1); dvec = [(A * x) % p2 for x in GAm1]
    inv0 = F.inv([x % p for x in GAm1]); invd0 = [(pow(A, -1, p) * x) % p for x in inv0]
    t = rmul(dvec, invd0); two_t = [(-x) % p2 for x in t]; two_t[0] = (two_t[0] + 2) % p2
    invd = rmul(invd0, two_t); corr = rmul(h, invd)
    g2 = [(G[i] - corr[i]) % p2 for i in range(d)]
    pows = [F.one()]
    for _ in range(2 * A): pows.append(rmul(pows[-1], g2))
    return g2, pows

def main():
    t0 = time.time()
    data = json.load(open('data_t2114.json', encoding='utf-8'))
    cells = data['cells']; pairs = data['pairs']; cats = data['orbit_catalogs']
    assert data['A_list'] == AS
    # expected cell keys
    exp_cells = [(A, p) for A in AS for p in PRIMES if A % p != 0]
    got_keys = [(c['A'], c['p']) for c in cells]
    assert sorted(got_keys) == sorted(exp_cells), ('cell keys', len(got_keys), len(exp_cells))
    cellmap = {(c['A'], c['p']): c for c in cells}
    rows_by_cell = collections.defaultdict(list)
    for r in pairs: rows_by_cell[(r['A'], r['p'])].append(r)
    PHI = {A: cyclotomic(A) for A in AS}
    PHIXP = {A: xpows_mod_phi(PHI[A], 4 * A + 5) for A in AS}
    bad = []
    fields_ok = 0; actual_total = 0; zero_total = 0; nonzero_total = 0; eq_total = 0; gt_total = 0; lt_total = 0
    over_rows = []; lift_nonzero = []; nonsquare_overlift = 0; non_split_gt = 0
    # cache Hensel lift per cell
    for (A, p) in exp_cells:
        cell = cellmap[(A, p)]; phi = PHI[A]; xp = PHIXP[A]; n = len(phi) - 1
        d = order_mod(p, A)
        if cell['d'] != d: bad.append(('d', A, p))
        if cell['c2'] != (1 if A % 2 == 0 else 0): bad.append(('c2', A, p))
        # Phi separable mod p: gcd(phi, phi') degree 0
        dphi = [(i * phi[i]) % p for i in range(1, len(phi))]
        if len(pgcd(phi, dphi, p)) - 1 != 0: bad.append(('sep', A, p))
        # root/field checks
        if d == 1:
            g = cell['root']
            if pow(g, A, p) != 1 or any(pow(g, A // q, p) == 1 for q in prime_divs(A)): bad.append(('root1', A, p))
            powg = [1]
            for _ in range(1, A): powg.append(powg[-1] * g % p)
            if len(set(powg)) != A: bad.append(('mu1', A, p))
            for a in range(1, A):
                if powg[a] * powg[A - a] % p != 1: bad.append(('inv1', A, p)); break
            pos = {v: a for a, v in enumerate(powg)}
            S = []
            for a in range(A):
                u1p = (powg[a] + 1) % p
                if u1p == 0: continue
                val = (-pow(u1p, -1, p)) % p
                if val in pos: S.append((a, pos[val]))
            g2 = lift_root_modp2(A, g, p); pows2 = [1]
            for _ in range(2 * A): pows2.append(pows2[-1] * g2 % (p * p))
            def lift_ok(a, b): return ((pows2[a + b] + pows2[b] + 1) % (p * p) == 0)
        else:
            m = cell['modulus']
            if not is_irreducible(m, p, d): bad.append(('irr', A, p)); continue
            F = Field(p, d, m); g = cell['root']
            if len(g) != d: bad.append(('gdim', A, p))
            if F.pow(g, A) != F.one() or any(F.pow(g, A // q) == F.one() for q in prime_divs(A)): bad.append(('root', A, p))
            powg = [F.one()]
            for _ in range(1, A): powg.append(F.mul(powg[-1], g))
            if len({tuple(x) for x in powg}) != A: bad.append(('mu', A, p))
            for a in range(1, A):
                if F.mul(powg[a], powg[A - a]) != F.one(): bad.append(('inv', A, p)); break
            pos = {tuple(v): a for a, v in enumerate(powg)}
            S = []
            for a in range(A):
                u1p = F.add(powg[a], F.one())
                if all(x == 0 for x in u1p): continue
                val = F.neg(F.inv(u1p)); b = pos.get(tuple(val))
                if b is not None: S.append((a, b))
            g2, pows2 = ext_lift(F, g, A, p)
            def lift_ok(a, b):
                lo = pows2[a + b]; lb = pows2[b]
                return all((lo[i] + lb[i] + (1 if i == 0 else 0)) % (p * p) == 0 for i in range(d))
        fields_ok += 1
        # check rows set equals S
        rows = rows_by_cell[(A, p)]
        if sorted((r['a'], r['b']) for r in rows) != sorted(S) or cell['c3'] != len(S):
            bad.append(('pairs', A, p, len(rows), len(S), cell['c3']))
        zero = common = eq = gt = lt = 0; hist = collections.Counter()
        for r in rows:
            a = r['a']; b = r['b']
            # direct close3 check g^b(g^a+1)+1 == 0
            if d == 1:
                if (powg[b] * (powg[a] + 1) + 1) % p != 0: bad.append(('close3', A, p, a, b))
            else:
                val = F.add(F.mul(powg[b], F.add(powg[a], F.one())), F.one())
                if val != F.zero(): bad.append(('close3', A, p, a, b))
            fpoly = [0] * (a + b + 1); fpoly[0] = 1; fpoly[b] += 1; fpoly[a + b] += 1
            deg = len(pgcd(phi, fpoly, p)) - 1
            R = resultant_actual(phi, xp, a, b)
            v = vp(R, p) if R != 0 else None
            lk = lift_ok(a, b)
            if deg != r['deg'] or R != r['R'] or v != r['v'] or bool(lk) != r['lift'] or (R == 0) != r['zero']:
                bad.append(('row', A, p, a, b, deg, r['deg'], R, r['R'], v, r['v'], lk, r['lift']))
            actual_total += 1
            if R == 0:
                zero += 1
                if not (A % 3 == 0 and a == b and a in (A // 3, 2 * A // 3) and deg == n and lk):
                    bad.append(('universal', A, p, a, b, deg))
            else:
                nonzero_total += 1; common += 1; hist[(v, deg)] += 1
                if v == deg: eq += 1
                elif v > deg:
                    gt += 1; over_rows.append(r)
                    if d > 1: non_split_gt += 1
                    if not (R == p * p and v == 2 and deg == 1 and lk):
                        bad.append(('overlift_form', A, p, a, b, R, v, deg, lk))
                    # gcd simple: degree 1 automatically squarefree
                else:
                    lt += 1; bad.append(('underlift', A, p, a, b, v, deg))
                if lk:
                    lift_nonzero.append(r)
                    if not (v > deg): bad.append(('lift_not_over', A, p, a, b))
        if (cell['zero'], cell['common'], cell['eq'], cell['gt'], cell['lt'], cell['c3']) != (zero, common, eq, gt, lt, len(S)):
            bad.append(('counts', A, p, cell, (zero, common, eq, gt, lt, len(S))))
        if cell['hist'] != {'%s,%s' % k: val for k, val in sorted(hist.items())}:
            bad.append(('hist', A, p))
        zero_total += zero; gt_total += gt; lt_total += lt; eq_total += eq
    # orbit catalogs
    cat_results = {}
    for key in ['39_79', '58_59', '78_79']:
        cat = cats[key]; A = cat['A']; p = cat['p']
        rows = rows_by_cell[(A, p)]; rowmap = {(r['a'], r['b']): r for r in rows}
        S = set(rowmap)
        units = [u for u in range(1, A) if math.gcd(u, A) == 1]
        # independent orbits of positive pairs via gcd>0 direct
        phi = PHI[A]; xp = PHIXP[A]; phim = [c % p for c in phi]; n = len(phi) - 1
        pos = set()
        for a in range(A):
            for b in range(A):
                fa = [0] * (a + b + 1); fa[0] = 1; fa[b] += 1; fa[a + b] += 1
                if len(pgcd(phim, fa, p)) - 1 > 0: pos.add((a, b))
        union = set()
        orb_info = collections.defaultdict(list)
        for (a, b) in S:
            orb = frozenset((u * a % A, u * b % A) for u in units)
            orb_info[orb].append((a, b))
        for orb, acts in orb_info.items(): union |= set(orb)
        sh_set = {(o['size'], o['intersection'], frozenset(tuple(x) for x in o['actual_pairs'])) for o in cat['orbits']}
        our_set = {(len(orb), len(acts), frozenset(acts)) for orb, acts in orb_info.items()}
        if sh_set != our_set: bad.append(('orbit_groups', key, len(sh_set), len(our_set)))
        sh_by_acts = {frozenset(tuple(x) for x in o['actual_pairs']): o for o in cat['orbits']}
        for orb, acts in orb_info.items():
            o = sh_by_acts.get(frozenset(acts))
            if o is None: bad.append(('orbit_missing', key)); continue
            ov = sorted(x for x in acts if rowmap[x]['R'] != 0 and rowmap[x]['v'] > rowmap[x]['deg'])
            if sorted(tuple(x) for x in o['over_lift']) != ov: bad.append(('orbit_over', key))
        if union != pos: bad.append(('union_direct', key, len(union), len(pos)))
        over_pos = sum(len(orb) for orb, acts in orb_info.items() if any(rowmap[x]['R'] != 0 and rowmap[x]['v'] > rowmap[x]['deg'] for x in acts))
        if (cat['c2'], cat['c3'], cat['union_size'], cat['direct_positive_pairs'], cat['over_lift_positive_pairs'], cat['num_orbits']) != (cellmap[(A, p)]['c2'], len(S), len(union), len(pos), over_pos, len(orb_info)):
            bad.append(('cat_totals', key, cat['c2'], cat['c3'], cat['union_size'], len(union), len(pos), over_pos, len(orb_info)))
        if sorted(tuple(x) for x in cat['actual_pairs']) != sorted(S): bad.append(('cat_actual', key))
        if {int(k): v for k, v in cat['orbit_size_hist'].items()} != dict(collections.Counter(len(o) for o in orb_info)):
            bad.append(('cat_size_hist', key))
        if {int(k): v for k, v in cat['intersection_hist'].items()} != dict(collections.Counter(len(v) for v in orb_info.values())):
            bad.append(('cat_inter_hist', key))
        cat_results[key] = dict(c2=cat['c2'], c3=cat['c3'], orbits=cat['num_orbits'], union=len(union), direct=len(pos), over_pos=over_pos)
    # summary and verdict flags
    over_keys = sorted(set((r['A'], r['p']) for r in over_rows))
    no_non_split = all(r['d'] == 1 for r in over_rows) and non_split_gt == 0
    lift_eq = set((r['A'], r['p'], r['a'], r['b']) for r in lift_nonzero) == set((r['A'], r['p'], r['a'], r['b']) for r in over_rows)
    over_form_ok = all(r['R'] == r['p'] * r['p'] and r['v'] == 2 and r['deg'] == 1 and r['lift'] for r in over_rows)
    max_v_over = max((r['v'] for r in over_rows), default=0)
    verdict = 'supports' if (not bad and over_keys == [(39, 79), (58, 59), (78, 79)] and no_non_split and lift_eq and over_form_ok and max_v_over == 2) else 'refutes'
    ok = (len(bad) == 0)
    print('T-2114 verifier: cells=%d fields_ok=%d actual_pairs=%d nonzero=%d zero=%d eq=%d over=%d under=%d bad=%d' % (
        len(exp_cells), fields_ok, actual_total, nonzero_total, zero_total, eq_total, gt_total, lt_total, len(bad)))
    for k, v in cat_results.items(): print('  catalog', k, v)
    print('  over-lift cells:', over_keys, 'non_split_gt=', non_split_gt, 'lift_nonzero_equals_over=', lift_eq, 'over_form_ok=', over_form_ok, 'max_v_over=', max_v_over)
    print('  verdict:', verdict, 'bad=', bad[:20])
    print('verifier_seconds=%.2f' % (time.time() - t0))
    final = {
        'task': 'T-2114', 'ok': ok, 'verdict': verdict, 'cells': len(exp_cells), 'fields_ok': fields_ok,
        'actual_pairs': actual_total, 'nonzero': nonzero_total, 'zero_resultant': zero_total, 'eq': eq_total,
        'over_lift': gt_total, 'under_lift': lt_total, 'bad_checks': len(bad),
        'over_lift_cells': [list(x) for x in over_keys], 'non_split_over_lift': non_split_gt,
        'hensel_nonzero_equals_overlift': lift_eq, 'overlift_R_p2_v2_deg1_lift': over_form_ok, 'max_v_overlift': max_v_over,
        'catalogs': cat_results, 'c3_39_79': cellmap[(39, 79)]['c3'],
        'verifier_seconds': round(time.time() - t0, 2),
    }
    line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1

if __name__ == '__main__':
    import sys
    sys.exit(main())
