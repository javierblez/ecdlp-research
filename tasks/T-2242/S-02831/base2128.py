#!/usr/bin/env python3
# T-2114: full nondegenerate census for A in {39,58,78}, primes p in [5,200], p not dividing A;
# actual close3 pairs, exact resultants (Bareiss determinant of multiplication-by-f matrix),
# deg gcd mod p, valuations, Hensel lifts mod p^2 (split and unramified extension rings),
# and full actual-pair unit-orbit catalogs for the three split over-lift cells.
# Fresh stdlib-only code, no peer or author code executed.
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

def pmul(a, b, p):
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0): return [0]
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: r[i + j] += x * y
    return [v % p for v in r]

def pgcd(a, b, p):
    a = [x % p for x in a]; b = [x % p for x in b]; ptrim(a); ptrim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = pdivmod(a, b, p); a, b = b, r
    return a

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
    def div_exact_monic(num, den):
        num = num[:]; q = [0] * (len(num) - len(den) + 1)
        for k in range(len(num) - len(den), -1, -1):
            c = num[k + len(den) - 1]; q[k] = c
            if c:
                for j in range(len(den)): num[k + j] -= c * den[j]
        assert all(v == 0 for v in num)
        return ptrim(q)
    def mulint(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y: r[i + j] += x * y
        return r
    phi = [0] * (A + 1); phi[0] = -1; phi[A] = 1
    for d in range(1, A):
        if A % d == 0:
            phi = div_exact_monic(phi, cyclotomic(d))
    return phi

class Field:
    def __init__(self, p, d, m):
        self.p = p; self.d = d; self.m = [x % p for x in m]
    def zero(self): return [0] * self.d
    def one(self): return [1] + [0] * (self.d - 1)
    def add(self, a, b): return [(x + y) % self.p for x, y in zip(a, b)]
    def neg(self, a): return [(-x) % self.p for x in a]
    def mul(self, a, b):
        return poly_mod_mul(a, b, self.m, self.p, self.d)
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
            qt1 = pmul(q, t1, p)
            n = max(len(t0), len(qt1)); nt = [0] * n
            for i in range(n):
                x = t0[i] if i < len(t0) else 0; y = qt1[i] if i < len(qt1) else 0
                nt[i] = (x - y) % p
            t0, t1 = t1, ptrim(nt)
        invlc = pow(r0[-1], -1, p)
        t0 = [(x * invlc) % p for x in t0]
        return (t0 + [0] * d)[:d]

def poly_mod_mul(a, b, m, mod, d=None):
    if d is None: d = len(m) - 1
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
        if e & 1: r = poly_mod_mul(r, b, m, p)
        b = poly_mod_mul(b, b, m, p); e >>= 1
    return ptrim(r)

IRR_CACHE = {}
def find_irreducible(p, d, seed):
    if (p, d) in IRR_CACHE: return IRR_CACHE[(p, d)]
    rng = random.Random(seed); qs = prime_divs(d)
    while True:
        cand = [rng.randrange(p) for _ in range(d)] + [1]
        needed = set([d] + [d // q for q in qs])
        cur = [0, 1]; vals = {}; ok = True
        for i in range(1, d + 1):
            cur = poly_pow_mod(cur, p, cand, p)
            if i in needed: vals[i] = cur
        if vals[d] != [0, 1]: ok = False
        if ok:
            for q in qs:
                v = vals[d // q]; n = max(len(v), 2); diff = [0] * n
                for k in range(n):
                    av = v[k] if k < len(v) else 0; bv = 1 if k == 1 else 0
                    diff[k] = (av - bv) % p
                if len(pgcd(cand, ptrim(diff), p)) - 1 != 0: ok = False; break
        if ok:
            IRR_CACHE[(p, d)] = cand
            return cand

def find_primitive_root(F, A, seed):
    p = F.p; d = F.d; q = p ** d; rng = random.Random(seed); qs = prime_divs(A); E = (q - 1) // A
    while True:
        h = [rng.randrange(p) for _ in range(d)]
        if all(x == 0 for x in h): continue
        g = F.pow(h, E)
        if all(x == 0 for x in g): continue
        if F.pow(g, A) != F.one(): continue
        if all(F.pow(g, A // t) != F.one() for t in qs): return g

# ---------- exact resultant via Bareiss ----------
def xpows_mod_phi(phi, kmax):
    n = len(phi) - 1; out = []
    v = [0] * n; v[0] = 1; out.append(v)
    for _ in range(kmax):
        c = v[-1]; nv = [0] * n; nv[0] = -c * phi[0]
        for i in range(1, n): nv[i] = v[i - 1] - c * phi[i]
        v = nv; out.append(v)
    return out

def resultant_actual(phi, xp, a, b):
    n = len(phi) - 1
    # columns: x^j * f mod phi = xp[j+a+b] + xp[j+b] + xp[j]
    M = [[0] * n for _ in range(n)]
    for j in range(n):
        c1 = xp[j + a + b]; c2 = xp[j + b]; c0 = xp[j]
        for i in range(n):
            M[i][j] = c1[i] + c2[i] + c0[i]
    # Bareiss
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
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - Mik * M[k][j]) // prev
            M[i][k] = 0
        prev = M[k][k]
        if prev == 0: return 0
    return sign * M[n - 1][n - 1]

def vp(n, p):
    if n == 0: return None
    n = abs(n); v = 0
    while n % p == 0: n //= p; v += 1
    return v

def gcd_deg(phi, a, b, p, xp_fp=None):
    f = [0] * (a + b + 1); f[0] = 1; f[b] += 1; f[a + b] += 1
    g = pgcd(phi, f, p)
    return len(g) - 1

# ---------- Hensel lifts mod p^2 ----------
def lift_root_modp2(A, r, p):
    # lift r mod p with r^A=1 mod p to r2 mod p^2 with r2^A=1 mod p^2
    rA = pow(r, A, p * p)
    t = ((1 - rA) // p) % p
    den = (A * pow(r, A - 1, p)) % p
    t = t * pow(den, -1, p) % p
    return r + t * p

def f_mod_p2(powmod, a, b, mod):
    return (powmod[a + b] + powmod[b] + 1) % mod

def lift_root_ext(F, g, A, p):
    # returns g2 in R=(Z/p^2)[x]/(m), Teichmuller lift of g with g2^A=1 mod p^2, and helper powers
    p2 = p * p; d = F.d; m = F.m
    def rmul(a, b): return poly_mod_mul(a, b, m, p2, d)
    def rpow(a, e):
        r = F.one(); b = a[:]
        while e:
            if e & 1: r = rmul(r, b)
            b = rmul(b, b); e >>= 1
        return r
    G = g[:]
    GA = rpow(G, A)
    h = GA[:]; h[0] = (h[0] - 1) % p2
    GAm1 = rpow(G, A - 1)
    dvec = [(A * x) % p2 for x in GAm1]
    # inverse of dvec in R: lift field inverse by Newton
    inv0 = F.inv([x % p for x in GAm1])
    # inverse of d mod p:
    invd0 = [(pow(A, -1, p) * x) % p for x in inv0]
    t = rmul(dvec, invd0)
    two_minus_t = [(-x) % p2 for x in t]; two_minus_t[0] = (two_minus_t[0] + 2) % p2
    invd = rmul(invd0, two_minus_t)
    # check dvec*invd == 1 mod p^2
    chk = rmul(dvec, invd)
    assert chk[0] % p2 == 1 and all(x % p2 == 0 for x in chk[1:])
    corr = rmul(h, invd)
    g2 = [(G[i] - corr[i]) % p2 for i in range(d)]
    # verify g2 mod p == g and g2^A == 1 mod p^2
    assert all(g2[i] % p == g[i] % p for i in range(d))
    chkA = rpow(g2, A)
    assert chkA[0] % p2 == 1 and all(x % p2 == 0 for x in chkA[1:])
    # precompute powers g2^k for k=0..2A
    pows = [F.one()]
    for _ in range(2 * A): pows.append(rmul(pows[-1], g2))
    return g2, pows

def ext_lift_ok(pows, a, b, p, d):
    p2 = p * p
    lo = pows[a + b]; lb = pows[b]
    return all(((lo[i] + lb[i]) % p2 == 0) for i in range(d)) and ((1) % p2 == 0 or True) and (((lo[0] + lb[0] + 1) % p2 == 0) and all((lo[i] + lb[i]) % p2 == 0 for i in range(1, d)))

# ---------- main ----------
def main():
    t0 = time.time()
    PHI = {A: cyclotomic(A) for A in AS}
    XP = {A: xpows_mod_phi(PHI[A], 4 * A + 5) for A in AS}
    data = {'task': 'T-2114', 'A_list': AS, 'primes': PRIMES, 'cells': [], 'pairs': [], 'orbit_catalogs': {}, 'summary': {}}
    all_pairs_rows = []
    total_cells = 0; total_actual = 0; total_zero = 0; total_gt = 0; total_lt = 0
    non_split_overlift = []
    cells_by_key = {}
    over_by_cell = collections.defaultdict(list)
    # Pre-cache fields per (A,p)
    for A in AS:
        phi = PHI[A]; xp = XP[A]
        for p in PRIMES:
            if A % p == 0: continue
            total_cells += 1
            d = order_mod(p, A)
            if d == 1:
                rng = random.Random(1000003 * A + p); qs = prime_divs(A); E = (p - 1) // A
                while True:
                    h = 1 + rng.randrange(p - 1); g = pow(h, E, p)
                    if g != 0 and pow(g, A, p) == 1 and all(pow(g, A // t, p) != 1 for t in qs): break
                modpoly = None; root = g; F = None
                powg = [1]
                for a in range(1, A): powg.append(powg[-1] * g % p)
                pos = {v: a for a, v in enumerate(powg)}
                pairs = []
                for a in range(A):
                    u1 = powg[a]
                    if (u1 + 1) % p == 0: continue
                    val = (-pow(u1 + 1, -1, p)) % p
                    if val in pos: pairs.append((a, pos[val]))
            else:
                m = find_irreducible(p, d, 1000003 * A + p + d)
                F = Field(p, d, m)
                g = find_primitive_root(F, A, 2000003 * A + p)
                modpoly = m; root = g
                powg = [F.one()]
                for a in range(1, A): powg.append(F.mul(powg[-1], g))
                pos = {tuple(v): a for a, v in enumerate(powg)}
                pairs = []
                for a in range(A):
                    u1p = F.add(powg[a], F.one())
                    if all(x == 0 for x in u1p): continue
                    val = F.neg(F.inv(u1p))
                    b = pos.get(tuple(val))
                    if b is not None: pairs.append((a, b))
            c2 = 1 if A % 2 == 0 else 0
            # Hensel precomputation for chosen root
            if d == 1:
                g2 = lift_root_modp2(A, g, p)
                pows_p2 = [1]
                for _ in range(2 * A): pows_p2.append(pows_p2[-1] * g2 % (p * p))
                g2_rep = g2; pows_rep = pows_p2
            else:
                g2_ext, pows_ext = lift_root_ext(F, g, A, p)
                pows_rep = pows_ext
            # rows for actual pairs
            cell_rows = []
            zero = common = eq = gt = lt = 0; hist = collections.Counter()
            for (a, b) in pairs:
                R = resultant_actual(phi, xp, a, b)
                dg = gcd_deg(phi, a, b, p)
                if R == 0:
                    zero += 1; v = None; lift_ok = True
                else:
                    v = vp(R, p)
                    # Hensel lift evaluation at chosen root g
                    if d == 1:
                        lift_ok = ((pows_rep[a + b] + pows_rep[b] + 1) % (p * p) == 0)
                    else:
                        lo = pows_rep[a + b]; lb = pows_rep[b]
                        lift_ok = all(((lo[i] + lb[i] + (1 if i == 0 else 0)) % (p * p)) == 0 for i in range(d))
                    common += 1; hist[(v, dg)] += 1
                    if v == dg: eq += 1
                    elif v > dg:
                        gt += 1; over_by_cell[(A, p)].append((a, b, R, v, dg))
                    else: lt += 1
                row = dict(A=A, p=p, d=d, a=a, b=b, deg=dg, v=v, R=R, lift=bool(lift_ok), zero=(R == 0))
                cell_rows.append(row); all_pairs_rows.append(row)
            total_actual += len(pairs); total_zero += zero; total_gt += gt; total_lt += lt
            cell = dict(A=A, p=p, d=d, modulus=modpoly, root=(root if d == 1 else root), c2=c2, c3=len(pairs),
                        zero=zero, common=common, eq=eq, gt=gt, lt=lt,
                        hist={'%s,%s' % k: v for k, v in sorted(hist.items())})
            data['cells'].append(cell); cells_by_key[(A, p)] = cell
            if d > 1 and gt:
                non_split_overlift.append((A, p))
    # orbit catalogs for three split over-lift cells
    for (A, p) in [(39, 79), (58, 59), (78, 79)]:
        cell = cells_by_key[(A, p)]
        units = [u for u in range(1, A) if math.gcd(u, A) == 1]
        actual = [(r['a'], r['b']) for r in all_pairs_rows if r['A'] == A and r['p'] == p]
        rowmap = {(r['a'], r['b']): r for r in all_pairs_rows if r['A'] == A and r['p'] == p}
        # orbits of all exponent pairs that contain at least one actual pair
        orb_map = {}
        seen_actual_orbits = {}
        for (a, b) in actual:
            orb = frozenset((u * a % A, u * b % A) for u in units)
            key = orb
            if key not in seen_actual_orbits: seen_actual_orbits[key] = []
            seen_actual_orbits[key].append((a, b))
        orbits = []
        union = set()
        for orb, acts in sorted(seen_actual_orbits.items(), key=lambda kv: (len(kv[0]), sorted(kv[1]))):
            union |= set(orb)
            vd = {(rowmap[x]['R'] == 0, rowmap[x]['v'], rowmap[x]['deg']) for x in acts}
            ovl = [x for x in acts if rowmap[x]['R'] != 0 and rowmap[x]['v'] > rowmap[x]['deg']]
            orbits.append(dict(size=len(orb), intersection=len(acts), actual_pairs=[list(x) for x in sorted(acts)],
                               over_lift=[list(x) for x in sorted(ovl)], statuses=sorted([list(s) for s in vd], key=str)))
        # direct all-exponent positive pairs by gcd mod p
        phi = PHI[A]
        # fast powx mod Phi mod p
        n = len(phi) - 1
        powx = []; v = [0] * n; v[0] = 1; powx.append(v)
        phim = [c % p for c in phi]
        for _ in range(2 * A - 1):
            c = v[-1]; nv = [0] * n; nv[0] = (-c * phim[0]) % p
            for i in range(1, n): nv[i] = (v[i - 1] - c * phim[i]) % p
            v = nv; powx.append(v)
        def gcd_deg_vec(vec):
            if all(x % p == 0 for x in vec): return n
            a = phim[:]; b = ptrim([x % p for x in vec])
            while not (len(b) == 1 and b[0] == 0):
                _, r = pdivmod(a, b, p); a, b = b, r
            return len(a) - 1
        pos_direct = set()
        p0 = powx[0]
        for a in range(A):
            for b in range(A):
                va = powx[a + b]; vb = powx[b]
                vec = [(va[i] + vb[i] + p0[i]) % p for i in range(n)]
                if gcd_deg_vec(vec) > 0: pos_direct.add((a, b))
        over_orbits = sum(o['size'] for o in orbits if o['over_lift'])
        pos_over_orbits = sum(o['size'] for o in orbits if any(rowmap[tuple(x)]['R'] != 0 and rowmap[tuple(x)]['v'] > rowmap[tuple(x)]['deg'] for x in o['actual_pairs']))
        data['orbit_catalogs']['%d_%d' % (A, p)] = dict(
            A=A, p=p, d=1, modulus=None, root=None, phi_A=len(units), c2=cell['c2'], c3=cell['c3'],
            actual_pairs=[list(x) for x in sorted(actual)],
            orbits=orbits, num_orbits=len(orbits), union_size=len(union), direct_positive_pairs=len(pos_direct),
            union_equals_direct=(union == pos_direct), over_lift_positive_pairs=pos_over_orbits,
            orbit_size_hist=dict(collections.Counter(o['size'] for o in orbits)),
            intersection_hist=dict(collections.Counter(o['intersection'] for o in orbits)),
            status_hist=dict(collections.Counter('%s|%s|%s' % (rowmap[x]['R'] == 0, rowmap[x]['v'], rowmap[x]['deg']) for x in actual)))
    # exception summary / over-lift actual rows
    over_rows = [r for r in all_pairs_rows if r['R'] != 0 and r['v'] > r['deg']]
    lift_rows = [r for r in all_pairs_rows if r['lift'] and r['R'] != 0]
    data['summary'] = dict(cells=total_cells, actual_pairs=total_actual, zero_resultant=total_zero,
                           nonzero=total_actual - total_zero, eq=total_actual - total_zero - total_gt - total_lt,
                           over_lift=total_gt, under_lift=total_lt, over_lift_rows=len(over_rows),
                           split_overlift=[(r['A'], r['p']) for r in over_rows], non_split_overlift=non_split_overlift,
                           lift_nonzero_count=len(lift_rows), lift_nonzero_equals_overlift=(set((r['A'], r['p'], r['a'], r['b']) for r in lift_rows) == set((r['A'], r['p'], r['a'], r['b']) for r in over_rows)))
    data['pairs'] = all_pairs_rows
    # also save validation reference against own sympy exploration (development only)
    json.dump(data, open('data_t2114.json', 'w'), separators=(',', ':'))
    print('DONE elapsed', round(time.time() - t0, 2), data['summary'])
    print('over-lift actual:')
    for (A, p), lst in over_by_cell.items():
        print(' ', A, p, len(lst), lst[:3])
    for key, cat in data['orbit_catalogs'].items():
        print('CAT', key, 'c2', cat['c2'], 'c3', cat['c3'], 'orbits', cat['num_orbits'], 'sizes', cat['orbit_size_hist'], 'inter', cat['intersection_hist'], 'union', cat['union_size'], 'direct', cat['direct_positive_pairs'], 'eq', cat['union_equals_direct'], 'over_pos', cat['over_lift_positive_pairs'], 'status', cat['status_hist'])

if __name__ == '__main__':
    main()
