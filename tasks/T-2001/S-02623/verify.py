#!/usr/bin/env python3
"""T-2001 stdlib-only verifier. Reads rows2001.zlib.b64 (+ rows2001.json if present),
re-certifies all 40 curves, checks row aggregates, re-simulates sample rows with an
independent Python implementation of the walk rules, and recomputes every headline
statistic (cluster bootstrap seed 20261219, R=2000). Last stdout line:
ECDLP_RESULT_JSON: {...} under 6 KB."""
import json, base64, zlib, math, random, os, sys, hashlib, time

R = 2000
SEED = 20261219
M64 = (1 << 64) - 1
def mix64(z):
    z &= M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return (z ^ (z >> 31)) & M64

class Rng:
    __slots__ = ('s',)
    def __init__(self, seed): self.s = seed & M64
    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & M64
        return mix64(self.s)

def seed_free(fold, J, esc, L, tr):
    return mix64(0x2001F00D ^ ((fold & M64) << 56) ^ (J << 40) ^ (esc << 32) ^ (L << 24) ^ tr ^ 0x9E3779B97F4A7C15)
def seed_cal(fold, J, tr):
    return mix64(0x2001CA1B ^ ((fold & M64) << 56) ^ (J << 40) ^ tr ^ 0x9E3779B97F4A7C15)
def seed_cap(fold, J, esc, L, tr):
    return mix64(0x2001CA9D ^ ((fold & M64) << 56) ^ (J << 40) ^ (esc << 32) ^ (L << 24) ^ tr ^ 0x9E3779B97F4A7C15)

# ---------------- number theory / curve certificates
def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d & 1 == 0: d >>= 1; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def eadd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def emul(k, P, p):
    Rr = None; A = P
    while k:
        if k & 1: Rr = eadd(Rr, A, p)
        k >>= 1
        if k: A = eadd(A, A, p)
    return Rr

def certify(curves):
    errs = []
    for c in curves:
        p = c['p']; r = c['r']; b = c['b']; P = (c['x'], c['y'])
        if not is_prime(p): errs.append((c['idx'], 'p'))
        if not is_prime(r): errs.append((c['idx'], 'r'))
        if r.bit_length() != 36: errs.append((c['idx'], 'rbits'))
        if (P[1] * P[1] - (P[0] ** 3 + b)) % p != 0: errs.append((c['idx'], 'oncurve'))
        if emul(r, P, p) is not None: errs.append((c['idx'], 'order'))
        if emul(r, (P[0], p - P[1]), p) is not None: errs.append((c['idx'], 'order_neg'))
        if r <= 4 * math.isqrt(p) + 10: errs.append((c['idx'], 'hasse_width'))
        if c['A'] == 2:
            if not (p == 6 * r - 1 and p % 3 == 2): errs.append((c['idx'], 'A2form'))
        else:
            if p % 3 != 1: errs.append((c['idx'], 'A6p'))
            bt = c['beta']
            if not (bt != 1 and pow(bt, 3, p) == 1 and (bt * bt + bt + 1) % p == 0): errs.append((c['idx'], 'beta'))
            if b % p == 0: errs.append((c['idx'], 'b0'))
    return errs

# ---------------- independent walk simulator (mirrors shipped walk2001.rs rules)
class Sim:
    def __init__(self, curves):
        self.curves = curves
        self.by_idx = {c['idx']: c for c in curves}
        self.cpos = {A: [c for c in curves if c['A'] == A] for A in (2, 6)}
        self.tabcache = {}
        self.halfp = {}
    def curve_at(self, A, cp): return self.cpos[A][cp]
    def table(self, c, J):
        key = (c['idx'], J)
        if key not in self.tabcache:
            rng = Rng(mix64(0x7AB1E2001 ^ ((c['idx'] & M64) << 32) ^ J))
            r = c['r']; p = c['p']; P = (c['x'], c['y'])
            tab = []
            for _ in range(J):
                a = 1 + rng.next() % (r - 1)
                tab.append(emul(a, P, p))
            self.tabcache[key] = tab
        return self.tabcache[key]
    def canon(self, c, x, y):
        p = c['p']; hp = (p - 1) // 2
        if c['A'] == 2:
            return (x, p - y if y > hp else y)
        bt = c['beta']
        b1 = bt * x % p; b2 = b1 * bt % p
        if b1 < x and b1 <= b2:
            xx, yy = b1, (0 if y == 0 else p - y)
        elif b2 < x and b2 < b1:
            xx, yy = b2, y
        else:
            xx, yy = x, y
        if yy > hp: yy = p - yy
        return (xx, yy)
    def step(self, c, tab, J, x, y, esc_arm, esc_next, erng):
        j = mix64(x) & (J - 1)
        if esc_next:
            if esc_arm == 1:
                j = (j + 1) % J
            else:
                j = (j + 1 + erng.next() % (J - 1)) % J
        tx, ty = tab[j]
        p = c['p']
        if x == tx:
            if (y + ty) % p == 0:
                res = None
            else:
                lam = 3 * x * x * pow(2 * y, -1, p) % p
                x3 = (lam * lam - 2 * x) % p; y3 = (lam * (x - x3) - y) % p
                res = (x3, y3)
        else:
            lam = (ty - y) * pow(tx - x, -1, p) % p
            x3 = (lam * lam - x - tx) % p; y3 = (lam * (x - x3) - y) % p
            res = (x3, y3)
        if res is None: res = (tx, ty)
        return self.canon(c, res[0], res[1])
    def free(self, A, cp, J, esc, L, seed, smax):
        c = self.curve_at(A, cp); tab = self.table(c, J); p = c['p']; r = c['r']; mask = 1023
        srng = Rng(mix64(seed ^ 0x1234ABCD9876FEDC))
        c0 = 1 + srng.next() % (r - 1)
        x, y = self.canon(c, *emul(c0, (c['x'], c['y']), p))
        erng = Rng(mix64(seed ^ 0xE5CA9E5CA9E5CA9E))
        epoch = {x: 0}; ring = [x] if L > 0 else []
        esc_next = False; nesc = 0; t = 0; last_dp = 0 if (x & mask) == 0 else -1
        while t < smax:
            x, y = self.step(c, tab, J, x, y, esc, esc_next, erng)
            esc_next = False
            t += 1
            handled = False
            if L > 0 and x in ring:
                nesc += 1; esc_next = True; epoch.clear()
                ring.append(x)
                if len(ring) > L: ring.pop(0)
                handled = True
            if not handled:
                s = epoch.get(x)
                if s is not None:
                    period = t - s; dpc = 1 if last_dp >= s else 0
                    return dict(adds=t, nesc=nesc, abs=1, period=period, dpc=dpc)
                epoch[x] = t
                if L > 0:
                    ring.append(x)
                    if len(ring) > L: ring.pop(0)
            if (x & mask) == 0: last_dp = t
        return dict(adds=smax, nesc=nesc, abs=0, period=0, dpc=0)
    def caprun(self, A, cp, J, esc, L, seed, scap):
        c = self.curve_at(A, cp); tab = self.table(c, J); p = c['p']; r = c['r']; mask = 1023; cap = 2048
        rrng = Rng(mix64(seed ^ 0xA5A5A5A5A5A5A5A5)); erng = Rng(mix64(seed ^ 0xE5CA9E5CA9E5CA9E))
        st = dict(x=0, y=0, ring=[], epoch={}, esc_next=False, nondp=0)
        def reseed():
            c0 = 1 + rrng.next() % (r - 1)
            xx, yy = self.canon(c, *emul(c0, (c['x'], c['y']), p))
            st['x'] = xx; st['y'] = yy; st['ring'] = [xx] if L > 0 else []
            st['esc_next'] = False; st['nondp'] = 0
            st['epoch'] = {xx: 0}
        reseed()
        adds = 0; capres = 0; direct = 0; nesc = 0
        while adds < scap:
            x, y = self.step(c, tab, J, st['x'], st['y'], esc, st['esc_next'], erng)
            st['x'] = x; st['y'] = y; st['esc_next'] = False; adds += 1
            if L > 0 and x in st['ring']:
                nesc += 1; st['esc_next'] = True; st['epoch'].clear()
                st['ring'].append(x)
                if len(st['ring']) > L: st['ring'].pop(0)
            else:
                if x in st['epoch']:
                    direct += 1; reseed()
                    st['nondp'] = 0 if (st['x'] & mask) == 0 else 1
                    continue
                st['epoch'][x] = adds
                if L > 0:
                    st['ring'].append(x)
                    if len(st['ring']) > L: st['ring'].pop(0)
            if (x & mask) == 0:
                st['nondp'] = 0
            else:
                st['nondp'] += 1
                if st['nondp'] >= cap:
                    capres += 1; reseed()
                    st['nondp'] = 0 if (st['x'] & mask) == 0 else 1
        return dict(adds=adds, capres=capres, direct=direct, nesc=nesc)

# ---------------- statistics
def pct(sorted_vals, p):
    n = len(sorted_vals)
    if n == 0: return 0.0
    x = (n - 1) * p / 100.0; lo = int(math.floor(x)); hi = int(math.ceil(x))
    if lo == hi: return sorted_vals[lo]
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (x - lo)

def dev_pois(K, mu):
    d = 0.0
    for k, m in zip(K, mu):
        if k > 0: d += k * math.log(k / m)
        d -= (k - m)
    return 2 * d

def fit_power(J, E, K, A):
    xs = [math.log(j) for j in J]; ys = [math.log(1.0 / (A * j)) + math.log(e) for j, e in zip(J, E)]
    a = 0.0; s = 0.0
    for _ in range(100):
        g0 = g1 = h00 = h01 = h11 = 0.0
        for i in range(len(J)):
            mu = math.exp(a + s * xs[i] + ys[i])
            g0 += K[i] - mu; g1 += (K[i] - mu) * xs[i]
            h00 += mu; h01 += mu * xs[i]; h11 += mu * xs[i] * xs[i]
        det = h00 * h11 - h01 * h01
        da = (h11 * g0 - h01 * g1) / det; ds = (-h01 * g0 + h00 * g1) / det
        a += da; s += ds
        if abs(da) + abs(ds) < 1e-11: break
    mu = [math.exp(a + s * xs[i] + ys[i]) for i in range(len(J))]
    return dict(C=math.exp(-a), beta=-s, dev=dev_pois(K, mu), aic=dev_pois(K, mu) + 4)

def fit_const(J, E, K, A):
    mu_tot = sum(e / (A * j) for j, e in zip(J, E)); chat = mu_tot / sum(K)
    mu = [e / (A * j) / chat for j, e in zip(J, E)]
    dev = dev_pois(K, mu)
    return dict(C=chat, dev=dev, aic=dev + 2)

def fit_sat(J, E, K, A, init=None):
    lam0 = [1.0 / (A * j) for j in J]
    def nll(lc, ga):
        C = math.exp(lc); s = 0.0
        for j, e, k in zip(J, E, K):
            mu = e * lam0[J.index(j)] / (1 + C * j ** (-ga))
            s += k * math.log(max(mu, 1e-300)) - mu
        return s
    if init is None:
        best = None; lc = 0.0; ga = 0.0
        for i in range(57):
            l1 = 14.0 * i / 56
            for g in range(41):
                g1 = 2.0 * g / 40
                v = nll(l1, g1)
                if best is None or v > best[0]: best = (v, l1, g1)
        ll, lc, ga = best
    else:
        lc = math.log(max(init[0], 1e-12)); ga = max(0.0, init[1]); ll = nll(lc, ga)
    sl = 0.25; sg = 0.1
    for _ in range(60):
        improved = False
        for dl, dg in ((sl, 0), (-sl, 0), (0, sg), (0, -sg), (sl, sg), (-sl, -sg)):
            nl = lc + dl; ng = max(0.0, ga + dg); v = nll(nl, ng)
            if v > ll + 1e-12: lc, ga, ll = nl, ng, v; improved = True
        if not improved:
            sl *= 0.5; sg *= 0.5
            if sl < 1e-6: break
    C = math.exp(lc); mu = [e / (A * j) / (1 + C * j ** (-ga)) for j, e in zip(J, E)]
    dev = dev_pois(K, mu)
    return dict(C=C, gamma=ga, dev=dev, aic=dev + 4)

def boot_ci_curve(curve_stats, base, rng, R):
    # curve_stats: list of [adds, events, ...]; returns rate, rlo, rhi, factor, flo, fhi
    n = len(curve_stats)
    adds = [v[0] for v in curve_stats]; ev = [v[1] for v in curve_stats]
    tot_a = sum(adds); tot_e = sum(ev); rate = tot_e / tot_a
    rs = []
    for _ in range(R):
        sa = 0; se = 0
        for _ in range(n):
            i = rng.randrange(n); sa += adds[i]; se += ev[i]
        rs.append(se / sa)
    rs.sort()
    rlo = pct(rs, 2.5); rhi = pct(rs, 97.5)
    fac = base / rate if tot_e > 0 else None
    fhi = base / rlo if rlo > 0 else None; flo = base / rhi if rhi > 0 else None
    return rate, rlo, rhi, fac, flo, fhi

def rnd(x, n=6):
    if x is None: return None
    if isinstance(x, float) and (not math.isfinite(x)): return None
    return round(x, n)

def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    zp = os.path.join(here, 'rows2001.zlib.b64')
    data = json.loads(zlib.decompress(base64.b64decode(open(zp, 'rb').read())).decode('utf-8'))
    curves = data['curves']
    errs = certify(curves)
    sim = Sim(curves)
    # check rows internal structure
    agg_errs = []
    free_map = {}
    for cell in data['free']:
        key = (cell['A'], cell['J'], cell['esc'], cell['L']); free_map[key] = cell
        cs = cell['curves']; evs = cell['events']
        if len(cs) != 20: agg_errs.append((key, 'curves'))
        if sum(c[1] for c in cs) != len(evs): agg_errs.append((key, 'evcount'))
        if sum(c[3] for c in cs) != 2000: agg_errs.append((key, 'trials'))
        for cp in range(20):
            e_adds = sum(e[2] for e in evs if e[0] == cp)
            exp = 100 * 50000 - sum(50000 - e[2] for e in evs if e[0] == cp)
            if cs[cp][0] != exp: agg_errs.append((key, 'adds', cp))
    cal_map = {}
    for cell in data['cal']:
        key = (cell['A'], cell['J']); cal_map[key] = cell
        cs = cell['curves']
        if len(cs) != 20 or sum(c[1] for c in cs) != 1200: agg_errs.append((key, 'cal'))
    cap_map = {}
    for cell in data['cap']:
        key = (cell['A'], cell['J'], cell['esc'], cell['L']); cap_map[key] = cell
        cs = cell['curves']
        if len(cs) != 20 or sum(c[0] for c in cs) != 200000000: agg_errs.append((key, 'cap'))
    # re-simulate samples
    sim_checks = 0; sim_mis = []
    for cell in data['free']:
        A, J, esc, L = cell['A'], cell['J'], cell['esc'], cell['L']
        evs = cell['events']
        if evs:
            cp, tr, adds, per, dpc = evs[0]
            if cp != tr % 20: sim_mis.append(['cp', A, J, esc, L, tr])
            seed = seed_free(A, J, esc, L, tr)
            rr = sim.free(A, cp, J, esc, L, seed, 50000)
            sim_checks += 1
            if (rr['adds'], rr['abs'], rr['period'], rr['dpc']) != (adds, 1, per, dpc):
                sim_mis.append(['free-ev', A, J, esc, L, tr, rr, adds, per, dpc])
        else:
            seed = seed_free(A, J, esc, L, 0)
            rr = sim.free(A, 0, J, esc, L, seed, 50000)
            sim_checks += 1
            if rr['abs'] != 0 or rr['adds'] != 50000:
                sim_mis.append(['free-cen', A, J, esc, L, rr])
    for row in data['cal_checks']:
        A, J, cp, tr, seed, adds, per = row
        if seed != seed_cal(A, J, tr): sim_mis.append(['cal-seed', row])
        rr = sim.free(A, cp, J, 2, 0, seed, 12 * A * J)
        sim_checks += 1
        if (rr['adds'], rr['abs'], rr['period']) != (adds, 1, per):
            sim_mis.append(['cal', row, rr])
    for row in data['cap_checks']:
        A, J, esc, L, cp, tr, seed, adds, capres, direct, nesc = row
        if seed != seed_cap(A, J, esc, L, tr): sim_mis.append(['cap-seed', row])
        rr = sim.caprun(A, cp, J, esc, L, seed, 200000)
        sim_checks += 1
        if (rr['adds'], rr['capres'], rr['direct'], rr['nesc']) != (adds, capres, direct, nesc):
            sim_mis.append(['cap', A, J, esc, L, rr, capres, direct, nesc])
    # ---- statistics
    rng = random.Random(SEED)
    cal = {}
    for (A, J), cell in sorted(cal_map.items()):
        cs = cell['curves']
        adds = sum(c[0] for c in cs); trials = sum(c[1] for c in cs)
        rate = trials / adds; base = 1.0 / (A * J)
        stat = [[c[0], c[1]] for c in cs]
        r, rlo, rhi, fac, flo, fhi = boot_ci_curve(stat, base, rng, R)
        cal['%d_%d' % (A, J)] = dict(A=A, J=J, adds=adds, trials=trials, censored=trials - sum(c[1] for c in cs), mean_step=adds / trials, cA=trials / adds * J, cA_ci=[rlo * J, rhi * J], ratio_to_baseline=base / rate)
    cells = {}; pooled = {}
    for (A, J, esc, L), cell in sorted(free_map.items()):
        cs = cell['curves']; base = 1.0 / (A * J)
        adds = sum(c[0] for c in cs); ev = sum(c[1] for c in cs); nesc = sum(c[2] for c in cs)
        stat = [[c[0], c[1]] for c in cs]
        r, rlo, rhi, fac, flo, fhi = boot_ci_curve(stat, base, rng, R)
        cells['%d_%d_%d_%d' % (A, J, esc, L)] = dict(A=A, J=J, esc=esc, L=L, adds=adds, events=ev, escapes=nesc, rate=r, rate_ci=[rlo, rhi], factor=fac, factor_ci=[flo, fhi])
    for A in (2, 6):
        for J in (64, 128, 256, 512):
            for L in (4, 16):
                cs = [[free_map[(A, J, 0, L)]['curves'][cp][i] + free_map[(A, J, 1, L)]['curves'][cp][i] for i in range(4)] for cp in range(20)]
                base = 1.0 / (A * J)
                adds = sum(c[0] for c in cs); ev = sum(c[1] for c in cs)
                r, rlo, rhi, fac, flo, fhi = boot_ci_curve([[c[0], c[1]] for c in cs], base, rng, R)
                pooled['%d_%d_%d' % (A, J, L)] = dict(A=A, J=J, L=L, adds=adds, events=ev, rate=r, rate_ci=[rlo, rhi], factor=fac, factor_ci=[flo, fhi])
    # negative control L4 vs L16 paired by curve, scopes all + per A,J
    neg = {}
    scopes = [('all', None)] + [('%d_%d' % (A, J), (A, J)) for A in (2, 6) for J in (64, 128, 256, 512)]
    for name, sc in scopes:
        d4 = {}; d16 = {}
        for (A, J, esc, L), cell in free_map.items():
            if sc is not None and (A, J) != sc: continue
            tgt = d4 if L == 4 else d16
            for cp in range(20):
                cidx = (A, cp)
                v = tgt.setdefault(cidx, [0, 0])
                v[0] += cell['curves'][cp][0]; v[1] += cell['curves'][cp][1]
        keys = sorted(set(d4) | set(d16))
        e4 = sum(d4[k][1] for k in keys); a4 = sum(d4[k][0] for k in keys)
        e16 = sum(d16[k][1] for k in keys); a16 = sum(d16[k][0] for k in keys)
        r4 = e4 / a4; r16 = e16 / a16
        diffs = []; ratios = []
        n = len(keys)
        a4s = [d4[k][0] for k in keys]; e4s = [d4[k][1] for k in keys]
        a16s = [d16[k][0] for k in keys]; e16s = [d16[k][1] for k in keys]
        for _ in range(R):
            x4a = x4e = x16a = x16e = 0
            for _ in range(n):
                i = rng.randrange(n); x4a += a4s[i]; x4e += e4s[i]; x16a += a16s[i]; x16e += e16s[i]
            q4 = x4e / x4a; q16 = x16e / x16a
            diffs.append(q4 - q16)
            ratios.append(q4 / q16 if q16 > 0 else 1e18)
        diffs.sort(); ratios.sort()
        neg[name] = dict(events4=e4, adds4=a4, events16=e16, adds16=a16, rate4=r4, rate16=r16, ratio=(r4 / r16 if r16 > 0 else None), ratio_ci=[pct(ratios, 2.5), pct(ratios, 97.5)], diff_ci=[pct(diffs, 2.5), pct(diffs, 97.5)])
    # fits H1/H2/H3 per A,L pooling esc arms, cluster bootstrap beta/gamma
    fits = {}
    for A in (2, 6):
        for L in (4, 16):
            Js = [64, 128, 256, 512]
            K = [pooled['%d_%d_%d' % (A, J, L)]['events'] for J in Js]
            E = [pooled['%d_%d_%d' % (A, J, L)]['adds'] for J in Js]
            h1 = fit_sat(Js, E, K, A); h2 = fit_power(Js, E, K, A); h3 = fit_const(Js, E, K, A)
            b2 = []; b1 = []
            for _ in range(300):
                idx = [rng.randrange(20) for _ in range(20)]
                Kb = []; Eb = []
                for J in Js:
                    ke = sum(free_map[(A, J, 0, L)]['curves'][i][1] + free_map[(A, J, 1, L)]['curves'][i][1] for i in idx)
                    ae = sum(free_map[(A, J, 0, L)]['curves'][i][0] + free_map[(A, J, 1, L)]['curves'][i][0] for i in idx)
                    Kb.append(ke); Eb.append(ae)
                b2.append(fit_power(Js, Eb, Kb, A)['beta'])
                b1.append(fit_sat(Js, Eb, Kb, A, init=(h1['C'], h1['gamma']))['gamma'])
            b2.sort(); b1.sort()
            fits['%d_%d' % (A, L)] = dict(A=A, L=L, J=Js, events=K, adds=E, H1=h1, H2=h2, H3=h3, beta_ci=[pct(b2, 2.5), pct(b2, 97.5)], gamma_ci=[pct(b1, 2.5), pct(b1, 97.5)])
    # cap proxy pooled over esc
    capp = {}
    for A in (2, 6):
        for J in (64, 128, 256, 512):
            for L in (4, 16):
                adds = cr = di = 0
                cs = []
                for cp in range(20):
                    a = crs = d = 0
                    for esc in (0, 1):
                        v = cap_map[(A, J, esc, L)]['curves'][cp]
                        a += v[0]; crs += v[1]; d += v[2]
                    cs.append([a, crs, d]); adds += a; cr += crs; di += d
                base = 1.0 / (A * J)
                # bootstrap proxy/direct discrepancy pooled over esc arms (resample curves)
                stat_ratio = []
                for _ in range(R):
                    xa = xc = xd = 0
                    for _ in range(20):
                        i = rng.randrange(20); xa += cs[i][0]; xc += cs[i][1]; xd += cs[i][2]
                    if xd > 0: stat_ratio.append(xc / xd)
                stat_ratio.sort()
                capp['%d_%d_%d' % (A, J, L)] = dict(adds=adds, caprestarts=cr, direct=di, proxy_rate=cr / adds, proxy_factor=base / (cr / adds), direct_factor=(base / (di / adds) if di else None), discrepancy=(cr / di if di else None), discrepancy_ci=[pct(stat_ratio, 2.5), pct(stat_ratio, 97.5)] if stat_ratio else None)
    # compact expected subset
    exp = dict(task='T-2001', curves_certified=len(curves) - len({e[0] for e in errs}), cert_errors=len(errs), agg_errors=len(agg_errs), sim_checks=sim_checks, sim_mismatches=len(sim_mis), free_events=sum(c['events'].__len__() for c in data['free']))
    for k in sorted(cal):
        exp['cal_cA_' + k] = rnd(cal[k]['cA'], 4)
    for k in sorted(pooled):
        exp['pool_ev_' + k] = pooled[k]['events']; exp['pool_F_' + k] = (rnd(pooled[k]['factor'], 1) if pooled[k]['factor'] else None)
    exp['neg_all_ratio'] = rnd(neg['all']['ratio'], 3); exp['neg_all_ratio_ci'] = [rnd(x, 3) for x in neg['all']['ratio_ci']]
    exp['neg_2_64_ratio'] = rnd(neg['2_64']['ratio'], 2); exp['neg_6_64_ratio'] = rnd(neg['6_64']['ratio'], 2)
    for k in sorted(fits):
        exp['fit_' + k + '_H2_beta'] = rnd(fits[k]['H2']['beta'], 3); exp['fit_' + k + '_H2_dev'] = rnd(fits[k]['H2']['dev'], 2); exp['fit_' + k + '_H1_gamma'] = rnd(fits[k]['H1']['gamma'], 3); exp['fit_' + k + '_H3_dev'] = rnd(fits[k]['H3']['dev'], 2)
    for k in ('2_64_4', '2_512_4', '6_64_4', '6_512_4'):
        exp['cap_' + k + '_proxyF'] = rnd(capp[k]['proxy_factor'], 2); exp['cap_' + k + '_disc'] = rnd(capp[k]['discrepancy'], 1)
    full = dict(task='T-2001', cert_errors=errs, agg_errors=agg_errs, sim_checks=sim_checks, sim_mismatches=sim_mis, cal=cal, cells=cells, pooled=pooled, neg=neg, fits=fits, cap=capp, expected=exp, verify_seconds=round(time.time() - t0, 2))
    txt = json.dumps(full, ensure_ascii=True, separators=(',', ':'))
    sys.stdout.write(txt + '\n')
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(exp, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000, len(last)
    sys.stdout.write(last + '\n')

if __name__ == '__main__':
    main()
