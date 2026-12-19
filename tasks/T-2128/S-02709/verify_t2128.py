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


import base64, lzma, os, sys, time

PRED_EXC = [(25, 11), (44, 5), (50, 11), (50, 31), (75, 31), (100, 41), (100, 61), (110, 31),
            (125, 101), (125, 151), (143, 53), (150, 31), (150, 61), (165, 31), (175, 71),
            (187, 103), (198, 37), (200, 41)]
PRED_ORB_SIZES = {2: 3, 4: 21, 6: 6, 8: 72, 12: 6, 16: 30, 20: 12, 24: 15}
PRED_INTER = {1: 156, 2: 9}
PRED_PRIMES = [5, 11, 19, 31, 37, 41, 47, 53, 59, 61, 71, 89, 97, 101, 103, 109, 113, 131, 137, 139, 151, 157, 163, 167, 179, 181, 191, 199]
HERE = os.path.dirname(os.path.abspath(__file__))

def openp(name):
    for p in (name, os.path.join(HERE, name)):
        if os.path.exists(p): return p
    raise FileNotFoundError(name)

def is_irreducible5(m, p):
    if len(m) != 6 or m[-1] % p != 1: return False
    # Rabin for prime d=5: x^{p^5}=x mod m and gcd(x^p-x, m)=1
    if poly_pow_mod([0, 1], p ** 5, m, p) != [0, 1]: return False
    xp = poly_pow_mod([0, 1], p, m, p)
    diff = [x % p for x in xp] + [0] * max(0, 2 - len(xp))
    diff[1] = (diff[1] - 1) % p
    return len(pgcd(m, ptrim(diff), p)) - 1 == 0

def rmul_p2(a, b, m, p2):
    return poly_mod_mul(a, b, m, p2, 5)

def rpow_p2(a, e, m, p2):
    r = [1, 0, 0, 0, 0]; b = a[:]
    while e:
        if e & 1: r = rmul_p2(r, b, m, p2)
        b = rmul_p2(b, b, m, p2); e >>= 1
    return r

def f_lift_ok(pows, a, b, p2):
    lo = pows[a + b]; lb = pows[b]
    return all((lo[i] + lb[i] + (1 if i == 0 else 0)) % p2 == 0 for i in range(5))

def main():
    t0 = time.time()
    raw = json.loads(lzma.decompress(base64.b85decode(open(openp('data_d5_2128.json.lzma.b85'), 'rb').read())).decode('utf-8'))
    assert raw.get('schema') == 't2128.d5/1'
    cells = raw['cells']; cats = raw['exception_catalogs']
    # independently enumerate all degree-5 cells
    PR = [p for p in range(5, 201) if all(p % d for d in range(2, math.isqrt(p) + 1))]
    exp_cells = [(A, p) for A in range(3, 201) for p in PR if A % p != 0 and pow(p, 5, A) == 1 and p % A != 1]
    got_cells = [(c['A'], c['p']) for c in cells]
    cells_match = (sorted(got_cells) == sorted(exp_cells))
    primes_got = sorted(set(p for A, p in exp_cells))
    primes_match = (primes_got == PRED_PRIMES)
    PHI = {A: cyclotomic(A) for A in range(3, 201)}
    c2_ok = 0; minus_ok_n = 0; root_ok_n = 0; univ_total = 0; extra_total = 0; c3_total = 0; over_total = 0
    dg_hist = collections.Counter(); exc_found = []; frob_ok = 0
    orbit_hit = 0; orbit_sizes = collections.Counter(); inter_hist = collections.Counter(); union_total = 0
    inv_ok_n = 0; closure_ok_n = 0; g2_all_n = 0; ship_g2_n = 0; bad_union_n = 0
    mod_ok_n = 0; pairs_ok_n = 0; bad_checks = 0; over_rows = []
    for c in cells:
        A = c['A']; p = c['p']; m = c['m']; g = c['g']; phi = PHI[A]
        if is_irreducible5(m, p): mod_ok_n += 1
        else: bad_checks += 1
        F = Field(p, 5, m)
        one = F.one(); zero = F.zero(); neg1 = F.neg(one)
        # exact order A root and mu_A powers
        powg = [one]
        for _ in range(1, A): powg.append(F.mul(powg[-1], g))
        qs = prime_divs(A)
        root_ok = (F.pow(g, A) == one and len(set(tuple(v) for v in powg)) == A and
                   F.mul(powg[A - 1], g) == one and all(powg[A // q] != one for q in qs))
        if root_ok: root_ok_n += 1
        else: bad_checks += 1
        pos = {tuple(v): a for a, v in enumerate(powg)}
        # mu_A inverses and full multiplication closure
        inv_ok = all(F.mul(powg[a], powg[(A - a) % A]) == one for a in range(A))
        closure_ok = all(F.mul(powg[a], powg[b]) == powg[(a + b) % A] for a in range(A) for b in range(A))
        if inv_ok: inv_ok_n += 1
        else: bad_checks += 1
        if closure_ok: closure_ok_n += 1
        else: bad_checks += 1
        # -1 in mu_A iff 2|A
        minus_idx = pos.get(tuple(neg1))
        if minus_idx == (A // 2 if A % 2 == 0 else None): minus_ok_n += 1
        else: bad_checks += 1
        # close2 unique pair (A/2,A/2) iff 2|A
        c2 = 0
        if A % 2 == 0:
            a2 = A // 2
            if F.mul(powg[a2], powg[a2]) == one and F.add(one, powg[a2]) == zero: c2 = 1
        if c2 == c['c2'] == (1 if A % 2 == 0 else 0): c2_ok += 1
        else: bad_checks += 1
        # close3 actual pairs enumerated from first principles
        pairs = []
        for a in range(A):
            den = F.add(powg[a], one)
            if den == zero: continue
            val = F.neg(F.inv(den)); b = pos.get(tuple(val))
            if b is not None: pairs.append((a, b))
        pairs.sort()
        ship_pairs = sorted((r[0], r[1]) for r in c['pairs'])
        if pairs == ship_pairs and len(pairs) == c['c3']: pairs_ok_n += 1
        else: bad_checks += 1
        c3_total += len(pairs)
        # independent Hensel lift g2 mod p^2
        g2, pows2 = lift_root_ext(F, g, A, p); p2 = p * p
        if all(g2[i] % p == g[i] % p for i in range(5)) and rpow_p2(g2, A, m, p2) == [1, 0, 0, 0, 0]:
            g2_all_n += 1
        else: bad_checks += 1
        rmap = {(r[0], r[1]): r for r in c['pairs']}
        extra = []; univ_rows = []; dg_extra = collections.Counter(); over = 0
        pair_bad = 0
        for (a, b) in pairs:
            r = rmap[(a, b)]
            if F.add(F.add(powg[(a + b) % A], powg[b]), one) != zero: pair_bad += 1
            dg = gcd_deg(phi, a, b, p)
            if dg != r[2]: pair_bad += 1
            is_u = (A % 3 == 0 and a == b and a in (A // 3, 2 * A // 3))
            if bool(r[4]) != is_u: pair_bad += 1
            lf = f_lift_ok(pows2, a, b, p2)
            if bool(r[3]) != lf: pair_bad += 1
            if is_u:
                univ_rows.append((a, b))
                if dg != len(phi) - 1 or not lf: pair_bad += 1
            else:
                extra.append((a, b)); dg_extra[dg] += 1
                if lf:
                    over += 1; over_rows.append([A, p, a, b, dg])
        hist_ship = {int(k): v for k, v in c['dg_extra_hist'].items()}
        if dict(dg_extra) != hist_ship: pair_bad += 1
        if c['univ'] != len(univ_rows) or c['extra'] != len(extra) or c['over'] != over or c['c3'] != len(pairs): pair_bad += 1
        if A % 3 == 0:
            if sorted(univ_rows) != sorted([(A // 3, A // 3), (2 * A // 3, 2 * A // 3)]): pair_bad += 1
        elif univ_rows: pair_bad += 1
        univ_total += len(univ_rows); extra_total += len(extra); over_total += over
        dg_hist.update(dg_extra)
        # Frobenius closure of actual extra set
        eset = set(extra)
        frob = all(((p * a) % A, (p * b) % A) in eset for (a, b) in extra)
        if bool(c['frob']) != frob: pair_bad += 1
        if extra:
            if frob: frob_ok += 1
            exc_found.append((A, p))
            key = '%d_%d' % (A, p)
            if key not in cats:
                pair_bad += 1
            else:
                cat = cats[key]
                if (cat['A'], cat['p']) != (A, p): pair_bad += 1
                if (list(cat['g2']) == g2 and rpow_p2(cat['g2'], A, m, p2) == [1, 0, 0, 0, 0] and
                        all(cat['g2'][i] % p == g[i] for i in range(5))):
                    ship_g2_n += 1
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
                dgmap = {(r[0], r[1]): r[2] for r in c['pairs'] if not r[4]}
                ours = sorted((len(orb), tuple(sorted(acts)), tuple(sorted(set(dgmap[x] for x in acts)))) for orb, acts in orb_map.items())
                theirs = sorted((o['size'], tuple(sorted(tuple(x) for x in o['actual'])), tuple(sorted(o['dgs']))) for o in cat['orbits'])
                if ours != theirs: pair_bad += 1
                # direct positive pairs: every pair in the U_A orbit union must have gcd>0; union dg histogram
                bad_u = 0; uhist = collections.Counter()
                for (a, b) in union:
                    dg = gcd_deg(phi, a, b, p)
                    if dg <= 0: bad_u += 1
                    uhist[dg] += 1
                if bad_u != cat['bad_union'] or bad_u != 0: pair_bad += 1
                bad_union_n += bad_u
                if {int(k): v for k, v in cat['dg_union_hist'].items()} != dict(uhist): pair_bad += 1
                if cat['orb_over'] != 0: pair_bad += 1
                for o in orb_map:
                    orbit_sizes[len(o)] += 1; orbit_hit += 1; union_total += len(o)
                for v in orb_map.values(): inter_hist[len(v)] += 1
        if pair_bad:
            bad_checks += pair_bad
    exc_sorted = sorted(exc_found)
    checks = {
        'cells_166': len(cells) == 166,
        'cells_match_enumerated_degree5': cells_match and len(exp_cells) == 166,
        'primes_28_match': primes_match and len(primes_got) == 28,
        'c2_ok_166': c2_ok == 166 and minus_ok_n == 166,
        'close3_total_258': c3_total == 258,
        'universal_84_42_cells': univ_total == 84 and sum(1 for c in cells if c['A'] % 3 == 0) == 42,
        'extra_174': extra_total == 174,
        'exception_cells_exact_18': exc_sorted == PRED_EXC,
        'zero_overlift_174': over_total == 0 and len(over_rows) == 0,
        'dg_extra_hist_5_114_10_60': dict(dg_hist) == {5: 114, 10: 60},
        'frobenius_closed_18': frob_ok == 18,
        'orbit_hit_total_165': orbit_hit == 165,
        'orbit_size_hist_exact': dict(orbit_sizes) == PRED_ORB_SIZES,
        'actual_per_orbit_hist_1_156_2_9': dict(inter_hist) == PRED_INTER,
        'positive_pairs_1854': union_total == 1854,
        'moduli_roots_inv_closure_g2_ok': mod_ok_n == 166 and root_ok_n == 166 and inv_ok_n == 166 and closure_ok_n == 166 and g2_all_n == 166,
        'pairs_ok_166': pairs_ok_n == 166,
        'shipped_exception_g2_match_18': ship_g2_n == 18,
        'direct_union_gcd_ok': bad_union_n == 0,
        'no_bad_checks': bad_checks == 0,
    }
    ok = all(checks.values())
    verdict = 'supports' if ok else 'refutes'
    def sdict(d): return {str(k): v for k, v in sorted(d.items())}
    final = {
        'task': 'T-2128', 'ok': ok, 'verdict': verdict, 'cells': len(cells), 'primes': len(primes_got),
        'c2_ok': c2_ok, 'minus_ok': minus_ok_n, 'close3_total': c3_total, 'universal': univ_total,
        'extra': extra_total, 'overlift': over_total, 'overlift_rows': over_rows[:3],
        'dg_extra_hist': sdict(dg_hist), 'exception_cells': [[a, p] for a, p in exc_sorted],
        'exception_match': exc_sorted == PRED_EXC, 'frobenius_closed': frob_ok,
        'orbit_hit_total': orbit_hit, 'orbit_size_hist': sdict(orbit_sizes),
        'actual_per_orbit_hist': sdict(inter_hist), 'positive_pairs': union_total, 'bad_union': bad_union_n,
        'inv_ok': inv_ok_n, 'closure_ok': closure_ok_n, 'g2_all_ok': g2_all_n, 'shipped_g2_match': ship_g2_n,
        'mod_ok': mod_ok_n, 'root_ok': root_ok_n, 'pairs_ok': pairs_ok_n, 'bad_checks': bad_checks,
        'checks': checks, 'verifier_seconds': round(time.time() - t0, 2),
    }
    print('T-2128 verifier: cells=%d primes=%d c2_ok=%d close3=%d univ=%d extra=%d overlift=%d exc=%d frob=%d orbits=%d union=%d bad=%d verdict=%s' % (
        len(cells), len(primes_got), c2_ok, c3_total, univ_total, extra_total, over_total, len(exc_sorted), frob_ok, orbit_hit, union_total, bad_checks, verdict))
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('checks', None); final.pop('exception_cells', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
