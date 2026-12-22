"""T-7402 pure-stdlib Cl(D) Cayley spectrum scaling test (seed 738612)."""
import json
import math
import random
import statistics
import sys
import time
SEED = 738612
N_CURVES = 40
KS = (6, 10, 14, 18, 22, 26)
P_LO, P_HI = (1 << 15, 1 << 16)

def sieve_primes(n):
    s = bytearray(b'\x01') * (n + 1)
    s[0:2] = b'\x00\x00'
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i:n + 1:i] = b'\x00' * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if s[i]]
SMALL = sieve_primes(2000)

def is_prime_small(n):
    if n < 2:
        return False
    for q in SMALL:
        if q * q > n:
            return True
        if n % q == 0:
            return n == q
    return True

def next_prime(n):
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not is_prime_small(n):
        n += 2
    return n

def is_squarefree(n):
    n = abs(n)
    for q in SMALL:
        if q * q > n:
            break
        if n % (q * q) == 0:
            return False
    return True

def factor_small(n):
    out = {}
    for q in SMALL:
        if q * q > n:
            break
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

def reduce_form(a, b, c):
    D = b * b - 4 * a * c
    while True:
        b %= 2 * a
        if b > a:
            b -= 2 * a
        c = (b * b - D) // (4 * a)
        if a > c or (a == c and b < 0):
            a, b, c = (c, -b, a)
            continue
        if (abs(b) == a or a == c) and b < 0:
            b = -b
            c = (b * b - D) // (4 * a)
            continue
        return (a, b, c)

def reduced_forms(D):
    forms = []
    bound = math.isqrt(-D // 3)
    while 3 * (bound + 1) * (bound + 1) <= -D:
        bound += 1
    while 3 * bound * bound > -D:
        bound -= 1
    for a in range(1, bound + 1):
        for b in range(-a, a + 1):
            num = b * b - D
            if num % (4 * a):
                continue
            c = num // (4 * a)
            if c < a:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            forms.append((a, b, c))
    return forms

def egcd(a, b):
    r0, r1, s0, s1, t0, t1 = (a, b, 1, 0, 0, 1)
    while r1:
        q = r0 // r1
        r0, r1 = (r1, r0 - q * r1)
        s0, s1 = (s1, s0 - q * s1)
        t0, t1 = (t1, t0 - q * t1)
    if r0 < 0:
        r0, s0, t0 = (-r0, -s0, -t0)
    return (r0, s0, t0)

def compose(f1, f2):
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    D = b1 * b1 - 4 * a1 * c1
    m1, m2 = ((1 - b1) // 2, (1 - b2) // 2)
    s = (b1 + b2) // 2
    f = (D - 1) // 4
    gens = ((a1 * a2, 0), (-a1 * m2, a1), (-a2 * m1, a2), (m1 * m2 + f, s))
    g, vx = (0, 0)
    for x, y in gens:
        if y == 0:
            continue
        if g == 0:
            if y > 0:
                g, vx = (y, x)
            else:
                g, vx = (-y, -x)
        else:
            gg, u, v = egcd(g, y)
            vx = u * vx + v * x
            g = gg
    assert g > 0
    A = 0
    for x, y in gens:
        pure = x - y // g * vx
        A = math.gcd(A, abs(pure))
    if A == 0:
        A = 1
    assert A % g == 0 and vx % g == 0
    ap = A // g
    bp = vx // g % ap
    b3 = (1 + 2 * bp) % (2 * ap)
    assert (b3 * b3 - D) % (4 * ap) == 0
    c3 = (b3 * b3 - D) // (4 * ap)
    return reduce_form(ap, b3, c3)

def pow_form(f, n, mul, ident):
    r = ident
    b = f
    while n:
        if n & 1:
            r = mul(r, b)
        n >>= 1
        if n:
            b = mul(b, b)
    return r

def prime_form(D, ell):
    if D % ell == 0 or pow(D % ell, (ell - 1) // 2, ell) != 1:
        return None
    root = next((r for r in range(1, ell) if (r * r - D) % ell == 0))
    b = root if root & 1 else ell - root
    while b % 2 == 0:
        b += ell
    while b > ell:
        b -= 2 * ell
    c = (b * b - D) // (4 * ell)
    assert b * b - 4 * ell * c == D
    return reduce_form(ell, b, c)

def legendre_and_cubes(p):
    leg = [-1] * p
    leg[0] = 0
    for i in range(1, (p + 1) // 2):
        leg[i * i % p] = 1
    cubes = [x * x % p * x % p for x in range(p)]
    return (leg, cubes)

def point_count(p, a, b, leg, cubes):
    total = 0
    for x in range(p):
        total += leg[(cubes[x] + a * x + b) % p]
    return p + 1 + total

def pmul3(u, v, a, b, p):
    u0, u1, u2 = u
    v0, v1, v2 = v
    c0 = u0 * v0
    c1 = u0 * v1 + u1 * v0
    c2 = u0 * v2 + u1 * v1 + u2 * v0
    c3 = u1 * v2 + u2 * v1
    c4 = u2 * v2
    return ((c0 - b * c3) % p, (c1 - a * c3 - b * c4) % p, (c2 - a * c4) % p)

def poly_gcd_mod(f, g, p):
    f = [x % p for x in f]
    g = [x % p for x in g]
    while f and f[-1] == 0:
        f.pop()
    while g and g[-1] == 0:
        g.pop()
    while g:
        while len(f) >= len(g):
            coef = f[-1] * pow(g[-1], p - 2, p) % p
            sh = len(f) - len(g)
            for i in range(len(g)):
                f[sh + i] = (f[sh + i] - coef * g[i]) % p
            while f and f[-1] == 0:
                f.pop()
        f, g = (g, f)
    return f

def cubic_no_root(p, a, b):
    res = (1, 0, 0)
    base = (0, 1, 0)
    e = p
    while e:
        if e & 1:
            res = pmul3(res, base, a, b, p)
        e >>= 1
        if e:
            base = pmul3(base, base, a, b, p)
    g = poly_gcd_mod([b, a, 0, 1], [res[0], (res[1] - 1) % p, res[2]], p)
    return len(g) == 1

def build_curves():
    rng = random.Random(SEED)
    curves = []
    seen = set()
    count_calls = 0
    p = None
    leg = cubes = None
    for _ in range(200000):
        if p is None:
            p = next_prime(rng.randrange(P_LO, P_HI))
            leg, cubes = legendre_and_cubes(p)
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        if not cubic_no_root(p, a, b):
            continue
        count_calls += 1
        r = point_count(p, a, b, leg, cubes)
        if not is_prime_small(r):
            continue
        t = p + 1 - r
        D = t * t - 4 * p
        if D >= 0 or D % 4 != 1 or (not is_squarefree(D)):
            continue
        if D in seen:
            continue
        forms = reduced_forms(D)
        h = len(forms)
        if h < 60 or h > 350:
            continue
        seen.add(D)
        curves.append({'p': p, 'a': a, 'b': b, 'r': r, 't': t, 'D': D, 'h': h})
        p = None
        if len(curves) == N_CURVES:
            break
        if len(curves) > N_CURVES:
            raise AssertionError
    return (curves, count_calls)

def build_group(D, kmax, forms, ident, mul):
    h = len(forms)
    gens_l = []
    gens_f = []
    for ell in SMALL:
        if ell == 2:
            continue
        f = prime_form(D, ell)
        if f is not None:
            gens_l.append(ell)
            gens_f.append(f)
        if len(gens_l) == kmax:
            break
    assert len(gens_l) == kmax
    assert len(set(gens_l)) == kmax
    for f in forms:
        assert mul(f, ident) == f
        assert mul(f, reduce_form(f[0], -f[1], f[2])) == ident
    drng = random.Random(abs(D) * 131 + 7 & 4294967295)
    for _ in range(60):
        f1, f2, f3 = (forms[drng.randrange(h)] for _ in range(3))
        assert mul(mul(f1, f2), f3) == mul(f1, mul(f2, f3))
    for ell, f in zip(gens_l, gens_f):
        assert f in forms
        a, b, c = f
        assert b * b - 4 * a * c == D
        assert D % ell != 0 and pow(D % ell, (ell - 1) // 2, ell) == 1
    bases = []
    orders = []
    for q, e in sorted(factor_small(h).items()):
        qe = q ** e
        syl = [f for f in forms if pow_form(f, qe, mul, ident) == ident]
        assert len(syl) == qe
        ordmap = {}
        for f in syl:
            o = qe
            while o > 1 and pow_form(f, o // q, mul, ident) == ident:
                o //= q
            ordmap[f] = o
        H = {ident}
        Hlist = [ident]
        total = 1
        while total < qe:
            best = None
            best_ord = 0
            for x in syl:
                if x in H:
                    continue
                o = ordmap[x]
                if o <= best_ord:
                    continue
                if pow_form(x, o // q, mul, ident) in H:
                    continue
                best, best_ord = (x, o)
            assert best is not None
            bases.append(best)
            orders.append(best_ord)
            pw = [ident]
            for _ in range(1, best_ord):
                pw.append(mul(pw[-1], best))
            Hlist = [mul(hv, pv) for hv in Hlist for pv in pw]
            H = set(Hlist)
            total *= best_ord
            assert len(H) == total
        assert total == qe
    items = [((), ident)]
    for g, o in zip(bases, orders):
        pw = [ident]
        for _ in range(1, o):
            pw.append(mul(pw[-1], g))
        items = [(coords + (z,), mul(form, pw[z])) for coords, form in items for z in range(o)]
    assert len(items) == h
    coord = {}
    for coords, form in items:
        assert form not in coord
        coord[form] = coords
    assert len(coord) == h
    for _ in range(100):
        f1, f2 = (forms[drng.randrange(h)], forms[drng.randrange(h)])
        c1, c2 = (coord[f1], coord[f2])
        csum = tuple(((c1[t] + c2[t]) % orders[t] for t in range(len(orders))))
        assert coord[mul(f1, f2)] == csum
    gen_coords = [coord[f] for f in gens_f]
    assert all((f in coord for f in gens_f))
    return (gens_l, gens_f, gen_coords, bases, orders, coord)

def iterate_chars(orders):
    r = len(orders)
    if r == 0:
        yield ()
        return
    j = [0] * r
    while True:
        yield tuple(j)
        idx = 0
        while idx < r:
            j[idx] += 1
            if j[idx] < orders[idx]:
                break
            j[idx] = 0
            idx += 1
        if idx == r:
            return

def spectrum_stats(orders, gen_coords, gen_forms, ident, h):
    r = len(orders)
    kmax = max(KS)
    vals = {k: [] for k in KS}
    kmax_idx = 0
    for j in iterate_chars(orders):
        cosines = []
        for i in range(kmax):
            c = gen_coords[i]
            ph = 0.0
            for t in range(r):
                if c[t]:
                    ph += j[t] * c[t] * (2.0 * math.pi / orders[t])
            cosines.append(math.cos(ph))
        pref = 0.0
        kpos = 0
        for k in KS:
            while kpos < k:
                pref += cosines[kpos]
                kpos += 1
            vals[k].append(pref / k)
        kmax_idx += 1
    assert kmax_idx == h
    out = {}
    for k in KS:
        spec = vals[k]
        assert abs(spec[0] - 1.0) < 1e-12
        rho2 = max((abs(x) for x in spec[1:]))
        lmin = min(spec)
        mult = {}
        for i in range(k):
            s = gen_forms[i]
            sinv = reduce_form(s[0], -s[1], s[2])
            mult[s] = mult.get(s, 0) + 1
            mult[sinv] = mult.get(sinv, 0) + 1
        exp_sum = h * mult.get(ident, 0) / (2.0 * k)
        exp_sq = h * sum((v * v for v in mult.values())) / (4.0 * k * k)
        got_sum = sum(spec)
        got_sq = sum((x * x for x in spec))
        assert abs(got_sum - exp_sum) < 1e-07, (k, got_sum, exp_sum)
        assert abs(got_sq - exp_sq) < 1e-07, (k, got_sq, exp_sq)
        assert all((-1.0 - 1e-09 <= x <= 1.0 + 1e-09 for x in spec))
        out[k] = {'rho2': rho2, 'lambda_min': lmin, 'spectral_bipartite': abs(lmin + 1.0) < 1e-08}
    return out

def quadratic_witnesses(orders, gen_coords):
    even = [t for t in range(len(orders)) if orders[t] % 2 == 0]
    counts = {k: 0 for k in KS}
    masks = {k: [] for k in KS}
    for mask in range(1 << len(even)):
        sel = [even[b] for b in range(len(even)) if mask >> b & 1]
        signs = []
        for i in range(max(KS)):
            c = gen_coords[i]
            par = sum((c[t] for t in sel)) & 1
            signs.append(-1 if par else 1)
        for k in KS:
            if all((s == -1 for s in signs[:k])):
                counts[k] += 1
                masks[k].append(mask)
    return (counts, masks)

def connected(group, k):
    orders, gen_coords, h = (group['orders'], group['gen_coords'], group['h'])
    r = len(orders)
    zero = tuple((0 for _ in range(r)))
    seen = {zero}
    stack = [zero]
    gens = [gen_coords[i] for i in range(k)]
    while stack:
        cur = stack.pop()
        for g in gens:
            nxt = tuple(((cur[t] + g[t]) % orders[t] for t in range(r)))
            if nxt not in seen:
                seen.add(nxt)
                if len(seen) == h:
                    return True
                stack.append(nxt)
    return len(seen) == h

def mixing_times(forms, ident, mul, gen_forms):
    h = len(forms)
    index = {f: i for i, f in enumerate(forms)}
    ident_i = index[ident]
    nbr = []
    for s in gen_forms:
        sinv = reduce_form(s[0], -s[1], s[2])
        dest = []
        for f in forms:
            dest.append((index[mul(f, s)], index[mul(f, sinv)]))
        nbr.append(dest)
    out = {}
    max_t = 250
    for k in KS:
        v = [0.0] * h
        v[ident_i] = 1.0
        target = 1.0 / h
        deg_inv = 1.0 / (2 * k)
        tm = None
        for t in range(1, max_t + 1):
            nv = [0.0] * h
            for x in range(h):
                val = v[x]
                if val == 0.0:
                    continue
                share = val * deg_inv
                for g in range(k):
                    y1, y2 = nbr[g][x]
                    nv[y1] += share
                    nv[y2] += share
            tv = 0.5 * sum((abs(nv[x] - target) for x in range(h)))
            v = nv
            if tv <= 0.05:
                tm = t
                break
        out[k] = tm
    return out

def main():
    t0 = time.time()
    curves, count_calls = build_curves()
    assert len(curves) == N_CURVES
    rows = []
    for ci, cv in enumerate(curves):
        D, h = (cv['D'], cv['h'])
        forms = reduced_forms(D)
        assert len(forms) == h
        ident = reduce_form(1, 1, (1 - D) // 4)
        assert ident in forms
        memo = {}

        def mul(f, g, memo=memo):
            key = (f, g)
            if key not in memo:
                memo[key] = compose(f, g)
            return memo[key]
        gens_l, gens_f, gen_coords, bases, orders, coord = build_group(D, max(KS), forms, ident, mul)
        group = {'ident': ident, 'orders': orders, 'h': h, 'gen_coords': gen_coords, 'forms': forms}
        spec = spectrum_stats(orders, gen_coords, gens_f, ident, h)
        wcount, wmasks = quadratic_witnesses(orders, gen_coords)
        conn = {k: connected(group, k) for k in KS}
        mix = mixing_times(forms, ident, mul, gens_f)
        by_k = {}
        for k in KS:
            rho_ram = 2.0 * math.sqrt(2 * k - 1) / (2 * k)
            structural_bip = wcount[k] > 0
            assert conn[k] or not (spec[k]['spectral_bipartite'] and structural_bip)
            if conn[k]:
                assert spec[k]['spectral_bipartite'] == structural_bip
            by_k[str(k)] = {'connected': conn[k], 'bipartite': structural_bip, 'quadratic_witness_count': wcount[k], 'spectral_bipartite': spec[k]['spectral_bipartite'], 'rho2': spec[k]['rho2'], 'rho_ram': rho_ram, 'ratio': spec[k]['rho2'] / rho_ram, 'lambda_min': spec[k]['lambda_min'], 'mixing_time': mix[k]}
        rows.append({'index': ci, 'p': cv['p'], 'a': cv['a'], 'b': cv['b'], 'r': cv['r'], 't': cv['t'], 'D': D, 'h': h, 'generator_primes': gens_l, 'group_orders': orders, 'by_k': by_k})
    summary = {}
    for k in KS:
        key = str(k)
        rs = [row['by_k'][key] for row in rows]
        rho2s = [x['rho2'] for x in rs]
        ratios = [x['ratio'] for x in rs]
        mixes = [x['mixing_time'] for x in rs if x['mixing_time'] is not None]
        summary[key] = {'k': k, 'rho_ram': rs[0]['rho_ram'], 'connected_count': sum((1 for x in rs if x['connected'])), 'bipartite_count': sum((1 for x in rs if x['bipartite'])), 'spectral_bipartite_count': sum((1 for x in rs if x['spectral_bipartite'])), 'median_rho2': statistics.median(rho2s), 'min_rho2': min(rho2s), 'max_rho2': max(rho2s), 'median_ratio': statistics.median(ratios), 'min_ratio': min(ratios), 'max_ratio': max(ratios), 'bipartite_curve_indices': [row['index'] for row in rows if row['by_k'][key]['bipartite']], 'mix_defined_count': len(mixes), 'median_mixing_time': statistics.median(mixes) if mixes else None, 'max_mixing_time': max(mixes) if mixes else None}
    med_ratios = [summary[str(k)]['median_ratio'] for k in KS]
    band_ok = all((1.0 <= x <= 1.35 for x in med_ratios))
    nonincreasing = all((med_ratios[i + 1] <= med_ratios[i] + 1e-12 for i in range(len(med_ratios) - 1)))
    conn_ok = all((summary[str(k)]['connected_count'] == N_CURVES for k in KS))
    nonbip_ok = all((summary[str(k)]['bipartite_count'] == 0 for k in KS))
    checks = {'all_connected_at_every_k': conn_ok, 'all_nonbipartite_at_every_k': nonbip_ok, 'median_ratio_in_band_1.0_1.35_all_k': band_ok, 'median_ratio_nonincreasing': nonincreasing}
    supports = all(checks.values())
    result = {'ok': True, 'task': 'T-7402', 'seed': SEED, 'curves': len(curves), 'p_window': [P_LO, P_HI], 'p_range': [min((r['p'] for r in rows)), max((r['p'] for r in rows))], 'h_range': [min((r['h'] for r in rows)), max((r['h'] for r in rows))], 'curve_candidates_point_counted': count_calls, 'no_sub_sqrt_claim': True, 'median_ratios_by_k': {str(k): summary[str(k)]['median_ratio'] for k in KS}, 'summary': summary, 'hypothesis_checks': checks, 'verdict': 'supports' if supports else 'refutes', 'elapsed_s': round(time.time() - t0, 3), 'curve_data': [{'i': r['index'], 'p': r['p'], 'r': r['r'], 't': r['t'], 'D': r['D'], 'h': r['h'], 'orders': r['group_orders'], 'connected': [r['by_k'][str(k)]['connected'] for k in KS], 'bipartite': [r['by_k'][str(k)]['bipartite'] for k in KS], 'witness_counts': [r['by_k'][str(k)]['quadratic_witness_count'] for k in KS], 'rho2': [round(r['by_k'][str(k)]['rho2'], 12) for k in KS], 'ratio': [round(r['by_k'][str(k)]['ratio'], 12) for k in KS], 'mixing_time': [r['by_k'][str(k)]['mixing_time'] for k in KS]} for r in rows]}
    print(json.dumps(result, separators=(',', ':'), sort_keys=True))
if __name__ == '__main__':
    main()
