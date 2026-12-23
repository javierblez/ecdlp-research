#!/usr/bin/env python3
"""T-7413 fresh deterministic pure-stdlib split-cell census, 230000 < p <= 240000."""
import sys, os, json, math, time, collections
from functools import lru_cache

SMALL_PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37)

# Precomputed smallest-prime-factor tables shared by all primes in the block.
_GLOBAL_N = 120010
_SPF = list(range(_GLOBAL_N + 1))
for _i in range(2, int(_GLOBAL_N ** 0.5) + 1):
    if _SPF[_i] == _i:
        for _j in range(_i * _i, _GLOBAL_N + 1, _i):
            if _SPF[_j] == _j:
                _SPF[_j] = _i
_ODD_PRIMES = [i for i in range(3, _GLOBAL_N + 1, 2) if _SPF[i] == i]
_PAR = [0] * (_GLOBAL_N + 1)
_SPR = [0] * (_GLOBAL_N + 1)
for _n in range(4, _GLOBAL_N + 1):
    _s = _SPF[_n]
    if _s != _n:
        _PAR[_n] = _n // _s
        _SPR[_n] = _s

def batch_q_arrays(ps):
    import bisect
    ms = [p * p for p in ps]
    M = 1
    for m in ms:
        M *= m
    maxbits = max((p - 1).bit_length() for p in ps)
    ref = ps[0] - 1
    h = maxbits - 1
    while h >= 0 and all((((p - 1) >> h) & 1) == ((ref >> h) & 1) for p in ps):
        h -= 1
    prefix = ref >> (h + 1) if h + 1 < maxbits else 0
    bases = []
    for m in ms:
        Mi = M // m
        bases.append((Mi * pow(Mi, -1, m)) % M)
    steps = []
    for j in range(h, -1, -1):
        bits = [((p - 1) >> j) & 1 for p in ps]
        if all(bits):
            steps.append((1, 0))
        elif not any(bits):
            steps.append((0, 0))
        else:
            E = 0
            for b, ei in zip(bits, bases):
                if b:
                    E += ei
            E %= M
            steps.append((2, E))
    lims = [(p - 1) // 2 + 1 for p in ps]
    maxlim = max(lims)
    lsub = _ODD_PRIMES[:bisect.bisect_right(_ODD_PRIMES, maxlim)]
    qarrs = [[0] * (maxlim + 1) for _ in ps]
    for l in lsub:
        R = pow(l, prefix, M) if prefix else 1
        lm1 = l - 1
        for kind, E in steps:
            R = (R * R) % M
            if kind == 1:
                R = (R * l) % M
            elif kind == 2:
                R = (R * (1 + lm1 * E)) % M
        for qarr, m, p in zip(qarrs, ms, ps):
            qarr[l] = (R % m - 1) // p
    for p, qarr in zip(ps, qarrs):
        p2 = p * p
        qarr[2] = (pow(2, p - 1, p2) - 1) // p
    return qarrs

def fast_roots_from_q(p, q):
    lim = (p - 1) // 2 + 1
    hits = []
    prev = 0
    ql = q
    par_l = _PAR
    spr_l = _SPR
    pp = p
    for n in range(2, lim + 1):
        s = spr_l[n]
        if s:
            v = ql[par_l[n]] + ql[s]
            if v >= pp:
                v -= pp
            ql[n] = v
            r = (n * v) % pp
        else:
            r = (n * ql[n]) % pp
        if r == prev:
            hits.append(n - 1)
        prev = r
    return hits

def fast_roots(p):
    import bisect
    lim = (p - 1) // 2 + 1
    p2 = p * p
    q = [0] * (lim + 1)
    sub = _ODD_PRIMES[:bisect.bisect_right(_ODD_PRIMES, lim)]
    for l in sub:
        q[l] = (pow(l, p - 1, p2) - 1) // p
    q[2] = (pow(2, p - 1, p2) - 1) // p
    hits = []
    prev = 0
    ql = q
    par_l = _PAR
    spr_l = _SPR
    pp = p
    for n in range(2, lim + 1):
        s = spr_l[n]
        if s:
            v = ql[par_l[n]] + ql[s]
            if v >= pp:
                v -= pp
            ql[n] = v
        else:
            v = ql[n]
        r = (n * v) % pp
        if r == prev:
            hits.append(n - 1)
        prev = r
    return hits

def pairs_from_hits(p, hits):
    pairs = set()
    for u in hits:
        if (u * u + u + 1) % p == 0:
            continue
        v = p - 1 - u
        invu = pow(u, p - 2, p)
        invv = pow(v, p - 2, p)
        for a, b in ((u, v), (v, u),
                     (invu, (v * invu) % p), ((v * invu) % p, invu),
                     (invv, (u * invv) % p), ((u * invv) % p, invv)):
            if a and b and (a + b + 1) % p == 0 and (a * a + a + 1) % p != 0:
                pairs.add((a, b))
    return sorted(pairs)

def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True

@lru_cache(maxsize=None)
def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            f[d] = e
        d = 3 if d == 2 else d + 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return tuple(sorted(f.items()))

def primroot(p, fac):
    qs = [q for q, _ in fac]
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in qs):
            return g
        g += 1

def divisors_with_phi(fac):
    out = [(1, 1, ())]
    for ell, e in fac:
        nxt = []
        for A, phiA, fl in out:
            nxt.append((A, phiA, fl))
            q = 1
            phi_q = 1
            for k in range(1, e + 1):
                q *= ell
                phi_q = (ell - 1) if k == 1 else phi_q * ell
                nxt.append((A * q, phiA * phi_q, fl + ((ell, k, q),)))
        out = nxt
    return out

def fermat_quotients(p, g):
    p2 = p * p
    qg = ((pow(g, p - 1, p2) - 1) // p) % p
    invg = pow(g, p - 2, p)
    qarr = [0] * p
    r = 1
    invr = 1
    qr = 0
    gg = g
    for _ in range(p - 1):
        qarr[r] = qr
        m = gg * r
        c = m // p
        r = m - c * p
        invr = (invr * invg) % p
        qr = (qg + qr + c * invr) % p
    return qarr

def s_p_pairs(p, q):
    raw = []
    half = (p - 1) // 2
    for u in range(1, half + 1):
        v = p - 1 - u
        if (1 + u * q[u] + v * q[v]) % p == 0:
            if (u * u + u + 1) % p != 0:
                raw.append((u, v))
    pairs = set()
    for u, v in raw:
        invu = pow(u, p - 2, p)
        invv = pow(v, p - 2, p)
        cand = ((u, v), (v, u),
                (invu, (v * invu) % p),
                ((v * invu) % p, invu),
                (invv, (u * invv) % p),
                ((u * invv) % p, invv))
        for a, b in cand:
            if a and b and (a + b + 1) % p == 0 and (a * a + a + 1) % p != 0:
                if (1 + a * q[a] + b * q[b]) % p == 0:
                    pairs.add((a, b))
    return sorted(pairs)

def bsgs_table(g, p, qcount=1):
    n = p - 1
    m = math.isqrt(n) + 1
    if qcount > 1:
        mm = math.isqrt(n * qcount) + 1
        if mm > m:
            m = min(n, mm)
    baby = {}
    e = 1
    for j in range(m):
        if e not in baby:
            baby[e] = j
        e = (e * g) % p
    factor = pow(pow(g, m, p), p - 2, p)
    return m, baby, factor

def dlog(y, g, p, m, baby, factor):
    cur = y
    for i in range(m + 1):
        j = baby.get(cur)
        if j is not None:
            val = i * m + j
            if val < p - 1:
                return val
        cur = (cur * factor) % p
    raise ValueError("discrete logarithm not found")

def orbit_key(a, b, A, facA):
    key = []
    L = 1
    phiL = 1
    for ell, e, _q in facA:
        va = e
        t = a
        for i in range(e):
            if t % ell:
                va = i
                break
            t //= ell
        vb = e
        t = b
        for i in range(e):
            if t % ell:
                vb = i
                break
            t //= ell
        d = min(va, vb, e)
        if d == e:
            key.append((e, 0, 0))
        else:
            r = ell ** (e - d)
            ad = (a // (ell ** d)) % r
            bd = (b // (ell ** d)) % r
            if ad % ell != 0:
                inv = pow(ad, -1, r)
                na, nb = 1, (bd * inv) % r
            else:
                inv = pow(bd, -1, r)
                na, nb = (ad * inv) % r, 1
            key.append((d, na, nb))
            L *= r
            phiL *= (ell - 1) * (ell ** (e - d - 1))
    return tuple(key), L, phiL

def s3_transforms(a, b, A):
    return ((a % A, b % A), (b % A, a % A),
            ((-a) % A, (b - a) % A), ((b - a) % A, (-a) % A),
            ((-b) % A, (a - b) % A), ((a - b) % A, (-b) % A))

def local_val(u, v, p, p3):
    f = (pow(u, p, p3) + pow(v, p, p3) + 1) % p3
    for val in range(3):
        if f % p:
            return val
        f //= p
    return 3

def process_prime(p, qarr=None):
    fac = factorize(p - 1)
    divs_all = divisors_with_phi(fac)
    ndiv = sum(1 for A, _, _ in divs_all if A >= 3)
    pairs = pairs_from_hits(p, fast_roots(p) if qarr is None else fast_roots_from_q(p, qarr))
    if not pairs:
        return {'p': p, 'primes': 1, 'cells': ndiv, 'hit': 0, 'sp_pairs': 0,
                'positives': 0, 'visible_mixed': 0, 'hidden_mixed': 0,
                'mixed': [], 'parentless': [], 'proper_rows': [],
                'anomalies': [], 'val_total': 0, 'val_bad': 0,
                'cats': {}, 'proper_pos': 0, 'proper_mixed': 0,
                'proper_primitive': 0}
    g = primroot(p, fac)
    m, baby, factor = bsgs_table(g, p, 2 * len(pairs))
    pair_infos = []
    for u, v in pairs:
        al = dlog(u, g, p, m, baby, factor)
        be = dlog(v, g, p, m, baby, factor)
        Lu = (p - 1) // math.gcd(al, p - 1)
        Lv = (p - 1) // math.gcd(be, p - 1)
        L = Lu // math.gcd(Lu, Lv) * Lv
        pair_infos.append((u, v, al, be, L))
    divs = [(A, phiA, fl) for A, phiA, fl in divs_all if A >= 3]
    full = p - 1
    p2 = p * p
    p3 = p2 * p
    cells = []
    val_total = 0
    val_bad = 0
    for A, phiA, facA in divs:
        entries = []
        step = full // A
        for u, v, al, be, L in pair_infos:
            if A % L == 0:
                if al % step or be % step:
                    raise RuntimeError("exponent divisibility failure")
                entries.append(((al // step) % A, (be // step) % A, L, u, v))
        if not entries:
            continue
        groups = {}
        for a, b, L, u, v in entries:
            key, Lc, phiL = orbit_key(a, b, A, facA)
            if Lc != L:
                raise RuntimeError("orbit L mismatch")
            if key not in groups:
                groups[key] = {'key': key, 'L': Lc, 'size': phiL, 'members': [(a, b, u, v)]}
            else:
                groups[key]['members'].append((a, b, u, v))
        orbits = []
        hist = collections.Counter()
        P = 0
        for key, gr in groups.items():
            size = gr['size']
            inter = len(gr['members'])
            if phiA % size:
                raise RuntimeError("phi divisibility failure")
            h = (phiA // size) * inter
            vals = [local_val(u, v, p, p3) for _a, _b, u, v in gr['members']]
            val_total += len(vals)
            val_bad += sum(1 for x in vals if x != 2)
            hist[h] += size
            P += size
            orbits.append({'key': key, 'L': gr['L'], 'size': size, 'inter': inter,
                           'h': h, 'members': gr['members'], 'vals': vals})
        key_to_idx = {o['key']: i for i, o in enumerate(orbits)}
        cid = [-1] * len(orbits)
        classes = []
        for i, o in enumerate(orbits):
            if cid[i] != -1:
                continue
            cidx = len(classes)
            members = set()
            a, b = o['members'][0][0], o['members'][0][1]
            for aa, bb in s3_transforms(a, b, A):
                key, _, _ = orbit_key(aa, bb, A, facA)
                j = key_to_idx.get(key)
                if j is None:
                    raise RuntimeError("S3 action did not close on cell orbits")
                members.add(j)
            for j in members:
                if cid[j] != -1 and cid[j] != cidx:
                    raise RuntimeError("affine class conflict")
                cid[j] = cidx
            classes.append(sorted(members))
        class_infos = []
        for ci, members in enumerate(classes):
            o = orbits[members[0]]
            class_infos.append({
                'index': ci,
                'size': len(members),
                'Ls': sorted(set(orbits[j]['L'] for j in members)),
                'sizes': sorted(set(orbits[j]['size'] for j in members)),
                'hs': sorted(set(orbits[j]['h'] for j in members)),
                'rep': list(o['members'][0][:2]),
                'rep_L': o['L'],
                'rep_size': o['size'],
                'rep_h': o['h'],
            })
        for i, o in enumerate(orbits):
            o['class'] = cid[i]
        cells.append({'A': A, 'phi': phiA, 'P': P, 'hist': dict(hist),
                      'orbits': orbits, 'classes': class_infos,
                      'class_sizes': [c['size'] for c in class_infos]})
    positives = sorted(cells, key=lambda c: c['A'])
    positives_out = []
    byA = {}
    for c in positives:
        A = c['A']
        phiA = c['phi']
        hist = c['hist']
        P = c['P']
        parents = []
        for c0 in positives:
            A0 = c0['A']
            if A0 >= A:
                break
            if A % A0 == 0:
                mm = A // A0
                K = phiA // c0['phi']
                parents.append({'A0': A0, 'm': mm, 'K': K, 'half_parent': mm == 2,
                                'P0': c0['P'], 'hist0': c0['hist'],
                                'class_sizes0': c0['class_sizes'],
                                'classes0': c0['classes'],
                                'Ls0': sorted(set(o['L'] for o in c0['orbits'])),
                                'parent_mixed': None})
        Ls = sorted(set(o['L'] for o in c['orbits']))
        min_parents = [L for L in Ls if L < A]
        inherited_P = sum(o['size'] for o in c['orbits'] if o['L'] < A)
        leftover_P = sum(o['size'] for o in c['orbits'] if o['L'] == A)
        visible = len(hist) >= 2
        hidden = (len(hist) == 1 and ((len(parents) > 0 and A in Ls) or len(Ls) >= 2))
        mixed = visible or hidden
        tval = None
        if leftover_P % (6 * phiA) == 0:
            tval = leftover_P // (6 * phiA)
        rec = {'p': p, 'A': A, 'A_full': A == full, 'phi': phiA, 'P': P,
               'hist': hist, 'Ls': Ls, 'min_parents': min_parents,
               'inherited_P': inherited_P, 'leftover_P': leftover_P,
               't': tval, 'visible': visible, 'hidden': hidden, 'mixed': mixed,
               'parents': parents, 'class_sizes': c['class_sizes'],
               'classes': c['classes'], 'orbits': c['orbits']}
        c['meta'] = rec
        byA[A] = c
        positives_out.append(rec)
    # parent_mixed flags now known
    for c in positives:
        rec = c['meta']
        for par in rec['parents']:
            par['parent_mixed'] = byA[par['A0']]['meta']['mixed']
    mixed_records = []
    parentless = []
    proper_rows = []
    anomalies = []
    cats = collections.Counter()
    proper_pos = proper_mixed = proper_primitive = 0
    for c in positives:
        rec = c['meta']
        A = rec['A']; phiA = rec['phi']; hist = rec['hist']; P = rec['P']
        classes = c['classes']
        orbits = c['orbits']
        if not rec['parents']:
            valid = (len(hist) == 1 and next(iter(hist.keys())) == 1 and
                     P % (6 * phiA) == 0)
            tp = P // (6 * phiA) if P % (6 * phiA) == 0 else None
            parentless.append({'p': p, 'A': A, 'phi': phiA, 'P': P, 'hist': hist,
                               't': tp, 'valid': valid, 'class_sizes': rec['class_sizes']})
            if not valid:
                anomalies.append({'type': 'parentless_law', 'p': p, 'A': A,
                                  'phi': phiA, 'P': P, 'hist': hist})
        if A < full:
            proper_pos += 1
            if not rec['parents']:
                proper_primitive += 1
            if rec['mixed']:
                proper_mixed += 1
            proper_rows.append({
                'p': p, 'A': A, 'phi': phiA, 'P': P, 'hist': hist,
                'primitive': len(rec['parents']) == 0,
                'mixed': rec['mixed'], 'visible': rec['visible'], 'hidden': rec['hidden'],
                'min_parents': rec['min_parents'],
                'parents': [[q['A0'], q['m'], q['K'], q['half_parent'],
                             q['P0'], q['parent_mixed']] for q in rec['parents']]
            })
        if rec['mixed']:
            leftover = rec['leftover_P']
            minp = rec['min_parents']
            tval = rec['t']
            p_orbs = [o for o in orbits if o['L'] == A]
            i_orbs = [o for o in orbits if o['L'] < A]
            inh_hkeys = sorted(set(o['h'] for o in i_orbs))
            cls = 'anomaly'
            c1_parent = None
            if leftover == 0:
                for par in rec['parents']:
                    if not par['parent_mixed']:
                        continue
                    if par['P0'] == P:
                        Kh = {par['K'] * h0: val for h0, val in par['hist0'].items()}
                        if Kh == hist:
                            cls = 'C1_inherited_mixed_copy'
                            c1_parent = par['A0']
                            break
                if cls == 'anomaly' and len(minp) >= 2:
                    cls = 'C2_multi_parent_zero_leftover_union'
            elif tval in (1, 2):
                if len(minp) == 1:
                    cls = 'C3_single_parent_packet_t%d' % tval
                elif len(minp) >= 2:
                    cls = 'C4_multi_parent_packet_t%d' % tval
            # standard law checks
            law_ok = True
            law_reasons = []
            if cls.startswith('C3') or cls.startswith('C4'):
                tt = tval
                if len(p_orbs) != 6 * tt:
                    law_ok = False; law_reasons.append('primitive_orbit_count')
                if any(o['size'] != phiA or o['h'] != 1 or o['inter'] != 1 for o in p_orbs):
                    law_ok = False; law_reasons.append('primitive_orbit_law')
                if any(any(v != 2 for v in o['vals']) for o in p_orbs):
                    law_ok = False; law_reasons.append('primitive_val_law')
                pcids = sorted(set(o['class'] for o in p_orbs))
                if sorted(len([o for o in p_orbs if o['class'] == ci]) for ci in pcids) != [6] * tt:
                    law_ok = False; law_reasons.append('primitive_class_law')
            for o in orbits:
                if any(v != 2 for v in o['vals']):
                    law_ok = False; law_reasons.append('orbit_val_law')
                if o['h'] != (phiA // o['size']) * o['inter']:
                    law_ok = False; law_reasons.append('orbit_h_law')
            if cls.startswith('C4'):
                if len(rec['parents']) < 2 or len(minp) < 2 or len(inh_hkeys) < 2:
                    law_ok = False; law_reasons.append('C4_mechanism')
            if cls == 'anomaly':
                law_ok = False; law_reasons.append('unclassified_mixed')
            if not law_ok:
                anomalies.append({'type': 'mixed_law', 'p': p, 'A': A,
                                  'classification': cls, 'reasons': sorted(set(law_reasons)),
                                  'hist': hist, 'min_parents': minp,
                                  'inherited_hkeys': inh_hkeys})
            cats[cls] += 1
            orbits_out = []
            for o in orbits:
                orbits_out.append({
                    'L': o['L'], 'size': o['size'], 'inter': o['inter'], 'h': o['h'],
                    'vals': o['vals'], 'class': o['class'],
                    'rep': list(o['members'][0][:2]),
                    'K_from_L': phiA // o['size'],
                })
            parents_out = []
            for par in rec['parents']:
                parents_out.append({
                    'A0': par['A0'], 'm': par['m'], 'K': par['K'],
                    'half_parent': par['half_parent'], 'parent_mixed': par['parent_mixed'],
                    'P0': par['P0'], 'hist0': par['hist0'],
                    'Ls0': par['Ls0'], 'class_sizes0': par['class_sizes0'],
                    'classes0': par['classes0'],
                })
            mixed_records.append({
                'p': p, 'A': A, 'phi': phiA, 'P': P, 'hist': hist,
                'Ls': rec['Ls'], 'min_parents': minp,
                'inherited_P': rec['inherited_P'], 'leftover_P': rec['leftover_P'],
                't': tval, 'visible': rec['visible'], 'hidden': rec['hidden'],
                'classification': cls, 'c1_parent': c1_parent,
                'inherited_hkeys': inh_hkeys,
                'class_sizes': rec['class_sizes'],
                'classes': classes,
                'orbits': orbits_out,
                'parents': parents_out,
            })
    if val_bad:
        anomalies.append({'type': 'local_val_not_2', 'p': p, 'count': val_bad})
    return {'p': p, 'primes': 1, 'cells': ndiv, 'hit': 1, 'sp_pairs': len(pairs),
            'positives': len(positives), 'visible_mixed': sum(1 for r in positives_out if r['visible']),
            'hidden_mixed': sum(1 for r in positives_out if r['hidden']),
            'mixed': mixed_records, 'parentless': parentless,
            'proper_rows': proper_rows, 'anomalies': anomalies,
            'val_total': val_total, 'val_bad': val_bad,
            'cats': dict(cats), 'proper_pos': proper_pos,
            'proper_mixed': proper_mixed, 'proper_primitive': proper_primitive}

# ---------------- modular resultant Legendre certificates ----------------
_CERT_CTX = {}

def cert_get_q(A, p, idx):
    key = (A, p)
    ctx = _CERT_CTX.get(key)
    if ctx is None:
        ctx = {'primes': [], 'k': 1}
        _CERT_CTX[key] = ctx
    while len(ctx['primes']) <= idx:
        k = ctx['k']
        ctx['k'] += 1
        q = k * A + 1
        if q == p:
            continue
        if is_prime(q):
            ctx['primes'].append(q)
    return ctx['primes'][idx]

def unit_mask(A):
    return [math.gcd(k, A) == 1 for k in range(A)]

def element_order_A(q, A, primesA):
    exp = (q - 1) // A
    h = 2
    while True:
        eta = pow(h, exp, q)
        if eta != 1 and all(pow(eta, A // ell, q) != 1 for ell in primesA):
            return eta
        h += 1

def legendre_resultant_mod_q(A, a, b, q, primesA, mask):
    eta = element_order_A(q, A, primesA)
    ta = pow(eta, a, q)
    tb = pow(eta, b, q)
    prod = 1
    qq = q
    if A % 2 == 0:
        ta2 = (ta * ta) % qq
        tb2 = (tb * tb) % qq
        za = ta
        zb = tb
        for k in range(1, A, 2):
            if mask[k]:
                prod = (prod * (za + zb + 1)) % qq
            za = (za * ta2) % qq
            zb = (zb * tb2) % qq
    else:
        za = ta
        zb = tb
        for k in range(1, A):
            if mask[k]:
                prod = (prod * (za + zb + 1)) % qq
            za = (za * ta) % qq
            zb = (zb * tb) % qq
    if prod == 0:
        return 0
    return pow(prod, (qq - 1) // 2, qq)

def cert_class(A, p, a, b, expected_square, facA, masks_cache):
    primesA = [ell for ell, _e, _q in facA]
    mask_key = A
    mask = masks_cache.get(mask_key)
    if mask is None:
        mask = unit_mask(A)
        masks_cache[mask_key] = mask
    if expected_square:
        syms = []
        idx = 0
        steps = 0
        while len(syms) < 3 and steps < 16:
            q = cert_get_q(A, p, idx)
            idx += 1
            steps += 1
            sym = legendre_resultant_mod_q(A, a, b, q, primesA, mask)
            if sym == 0:
                continue
            syms.append({'q': q, 'symbol': 1 if sym == 1 else -1})
        ok = len(syms) >= 3 and all(s['symbol'] == 1 for s in syms)
        return {'expected': 1, 'ok': ok, 'tests': syms}
    else:
        tests = []
        idx = 0
        while idx < 24:
            q = cert_get_q(A, p, idx)
            idx += 1
            sym = legendre_resultant_mod_q(A, a, b, q, primesA, mask)
            if sym == 0:
                continue
            symbol = 1 if sym == 1 else -1
            tests.append({'q': q, 'symbol': symbol})
            if symbol == -1:
                return {'expected': -1, 'ok': True, 'tests': tests}
        return {'expected': -1, 'ok': False, 'tests': tests}

def compute_certificates(mixed_records):
    # facA cache for all A encountered
    fac_cache = {}
    masks_cache = {}
    def facA_of(A):
        f = fac_cache.get(A)
        if f is None:
            fac = factorize(A)
            f = tuple((ell, e, ell ** e) for ell, e in fac)
            fac_cache[A] = f
        return f
    results = []
    anomalies = []
    for mr in mixed_records:
        p = mr['p']; A = mr['A']; phiA = mr['phi']
        facA = facA_of(A)
        child_certs = []
        for cl in mr['classes']:
            L = cl['rep_L']
            phiL = cl['rep_size']
            K = phiA // phiL
            expected_square = (L < A and K % 2 == 0)
            a, b = cl['rep']
            cert = cert_class(A, p, a, b, expected_square, facA, masks_cache)
            child_certs.append({'class': cl['index'], 'size': cl['size'],
                                'L': L, 'K_from_L': K, 'rep': [a, b],
                                'expected': 'square' if expected_square else 'nonsquare',
                                'ok': cert['ok'], 'tests': cert['tests']})
            if not cert['ok']:
                anomalies.append({'type': 'legendre_law', 'p': p, 'A': A,
                                  'role': 'child', 'class': cl['index'], 'L': L,
                                  'expected': 'square' if expected_square else 'nonsquare',
                                  'tests': cert['tests']})
        parent_certs = []
        # all parent primitive classes expected nonsquare
        for par in mr['parents']:
            A0 = par['A0']
            fac0 = facA_of(A0)
            for cl in par['classes0']:
                if cl['rep_L'] != A0:
                    continue
                a, b = cl['rep']
                cert = cert_class(A0, p, a, b, False, fac0, masks_cache)
                parent_certs.append({'A0': A0, 'class': cl['index'],
                                     'size': cl['size'], 'L': cl['rep_L'],
                                     'rep': [a, b], 'expected': 'nonsquare',
                                     'ok': cert['ok'], 'tests': cert['tests']})
                if not cert['ok']:
                    anomalies.append({'type': 'legendre_law', 'p': p, 'A': A,
                                      'role': 'parent', 'parent_A0': A0,
                                      'class': cl['index'], 'L': cl['rep_L'],
                                      'expected': 'nonsquare', 'tests': cert['tests']})
        results.append({'p': p, 'A': A, 'child_certs': child_certs,
                        'parent_certs': parent_certs})
    return results, anomalies

def main():
    LO = 230000
    HI = 240000
    primes = [n for n in range(LO + 1, HI + 1) if is_prime(n)]
    results = []
    for start in range(0, len(primes), 10):
        ps = primes[start:start + 10]
        qarrs = batch_q_arrays(ps)
        for p, qarr in zip(ps, qarrs):
            results.append(process_prime(p, qarr))
    totals = {
        'range': [LO, HI],
        'primes': 0, 'cells': 0, 'hit_primes': 0, 'sp_pairs': 0,
        'positives': 0, 'visible_mixed': 0, 'hidden_mixed': 0,
        'val_total': 0, 'val_bad': 0,
        'proper_pos': 0, 'proper_mixed': 0, 'proper_primitive': 0,
    }
    cats = collections.Counter()
    parentless = []
    proper_rows = []
    mixed_records = []
    anomalies = []
    for r in results:
        totals['primes'] += r['primes']
        totals['cells'] += r['cells']
        totals['hit_primes'] += r['hit']
        totals['sp_pairs'] += r['sp_pairs']
        totals['positives'] += r['positives']
        totals['visible_mixed'] += r['visible_mixed']
        totals['hidden_mixed'] += r['hidden_mixed']
        totals['val_total'] += r['val_total']
        totals['val_bad'] += r['val_bad']
        totals['proper_pos'] += r['proper_pos']
        totals['proper_mixed'] += r['proper_mixed']
        totals['proper_primitive'] += r['proper_primitive']
        cats.update(r['cats'])
        parentless.extend(r['parentless'])
        proper_rows.extend(r['proper_rows'])
        mixed_records.extend(r['mixed'])
        anomalies.extend(r['anomalies'])
    # certificates for mixed cells only
    certs, cert_anoms = compute_certificates(mixed_records)
    anomalies.extend(cert_anoms)
    # parentless distribution
    pl_dist = collections.Counter()
    pl_valid = 0
    for r in parentless:
        if r['valid']:
            pl_valid += 1
            pl_dist[str(r['t'])] += 1
    # cumulative atlas from pre-registered verified base 10000<p<=230000
    base = {'primes': 19221, 'cells': 384661, 'positives': 4070, 'mixed': 108,
            'parentless': {'1': 2505, '2': 118, '3': 2, '4': 1}}
    cum_pl = collections.Counter(base['parentless'])
    cum_pl.update(pl_dist)
    cumulative = {
        'range': [10000, 240000],
        'primes': base['primes'] + totals['primes'],
        'cells': base['cells'] + totals['cells'],
        'positives': base['positives'] + totals['positives'],
        'mixed': base['mixed'] + len(mixed_records),
        'parentless': dict(sorted(cum_pl.items(), key=lambda kv: int(kv[0]))),
        'parentless_total': sum(cum_pl.values()),
    }
    # proper order details
    proper_primitive_mixed = sum(1 for row in proper_rows if row['primitive'] and row['mixed'])
    # Pre-registered verdict
    c4_records = [mr for mr in mixed_records if mr['classification'].startswith('C4')]
    c4_ok = True
    for mr in c4_records:
        inh_h = [o['h'] for o in mr['orbits'] if o['L'] < mr['A']]
        if len(mr['min_parents']) < 2 or len(set(inh_h)) < 2 or mr['t'] not in (1, 2):
            c4_ok = False
    verdict = 'supports' if not anomalies and c4_ok else 'refutes'
    # Compact public output plus detailed artifact file
    summary = {
        'ok': True,
        'task': 'T-7413',
        'verdict': verdict,
        'range': [LO, HI],
        'primes': totals['primes'],
        'cells': totals['cells'],
        'hit_primes': totals['hit_primes'],
        'sp_pairs': totals['sp_pairs'],
        'positives': totals['positives'],
        'visible_mixed': totals['visible_mixed'],
        'hidden_mixed': totals['hidden_mixed'],
        'mixed_total': len(mixed_records),
        'c1': cats.get('C1_inherited_mixed_copy', 0),
        'c2': cats.get('C2_multi_parent_zero_leftover_union', 0),
        'c3': sum(v for k, v in cats.items() if k.startswith('C3')),
        'c4': sum(v for k, v in cats.items() if k.startswith('C4')),
        'anomalies': len(anomalies),
        'val_bad': totals['val_bad'],
        'proper_pos': totals['proper_pos'],
        'proper_mixed': totals['proper_mixed'],
        'proper_primitive': totals['proper_primitive'],
        'proper_primitive_mixed': proper_primitive_mixed,
        'parentless_total': len(parentless),
        'parentless_valid': pl_valid,
        'parentless_dist': dict(sorted(pl_dist.items(), key=lambda kv: int(kv[0]))),
        'cumulative': cumulative,
    }
    detailed = {
        'summary': summary,
        'totals': totals,
        'categories': dict(cats),
        'parentless_dist': summary['parentless_dist'],
        'mixed': mixed_records,
        'certificates': certs,
        'proper_rows': proper_rows,
        'parentless': parentless,
        'anomalies': anomalies,
        'c4_mechanism_ok': c4_ok,
    }
    with open('results.json', 'w') as f:
        json.dump(detailed, f, indent=1, sort_keys=True)
    # deterministic compact stdout
    print(json.dumps(summary, sort_keys=True))
    if verdict != 'supports' or anomalies:
        sys.exit(1)

if __name__ == '__main__':
    main()
