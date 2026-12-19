#!/usr/bin/env python3
"""T-2098 stdlib verifier: certifies 20 k=32 curves, decodes 24,000 x 8-byte rows
(flags u8, adds u24, krec u32), re-derives the planted scalar for every row and checks
krec == n and [krec]P == Q for all 24,000 solved rows, recomputes completion/censoring,
C(1,s)/T0, q=(C(J,s)-C(1,s))/((J-1)s) with 2000-replicate curve-cluster 95% CIs,
latency signal (J-1)s/T0, support/refute/inconclusive verdict per T-2098, and an
independent Python replica of 4 rows. Final stdout line JSON < 6 KB."""
import base64, json, lzma, math, os, random, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
KS = [32]
US = [1.0 / 1024.0, 1.0 / 512.0, 1.0 / 256.0]
JS = [1, 32, 128, 512]
NC = 20
NS = 100
NROW = len(US) * len(JS) * NC * NS
BOOT = 2000
BSEED = 20261219
M64 = (1 << 64) - 1
G = 0x9E3779B97F4A7C15


def find(name):
    for d in (HERE, os.getcwd()):
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return name


def mix64(z):
    z = (z + G) & M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return z ^ (z >> 31)


def seedof(ui, ji, c, s):
    j = JS[ji]
    jidx = (j & -j).bit_length() - 1
    return mix64((1 << 56) ^ ((ui + 1) << 48) ^ ((jidx + 1) << 40) ^ ((c + 1) << 24) ^ ((s + 1) << 8) ^ 0x2098)


class Rng:
    def __init__(self, seed):
        self.s = seed & M64
    def next(self):
        self.s = (self.s + G) & M64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
        return z ^ (z >> 31)
    def below(self, n):
        return self.next() % n


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def padd(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def pmul(k, P, p, b):
    R = None
    Q = P
    while k:
        if k & 1:
            R = padd(R, Q, p, b)
        Q = padd(Q, Q, p, b)
        k >>= 1
    return R


def pct(sv, q):
    n = len(sv)
    pos = (n - 1) * q
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return sv[lo]
    return sv[lo] + (sv[hi] - sv[lo]) * (pos - lo)


def replica(cur, ui, ji, seed_idx):
    k, p, b, r, px, py = cur['k'], cur['p'], cur['b'], cur['r'], cur['px'], cur['py']
    P = (px, py)
    dpbits = round(math.log2(max(US[ui] * math.sqrt(r), 2.0)))
    s = 1 << dpbits
    mask = s - 1
    T0 = math.sqrt(math.pi * r / 2.0)
    cap = int(math.floor(20.0 * T0 + 0.5))
    J = JS[ji]
    rng = Rng(seedof(ui, ji, cur['idx'], seed_idx))
    n = 1 + rng.below(r - 1)
    Q = pmul(n, P, p, b)
    incs = []
    while len(incs) < 64:
        ia = rng.below(r); ib = rng.below(r)
        ip = padd(pmul(ia, P, p, b), pmul(ib, Q, p, b), p, b)
        if ip is not None:
            incs.append((ia, ib, ip))
    def rerand():
        while True:
            a = rng.below(r); bb = rng.below(r)
            pt = padd(pmul(a, P, p, b), pmul(bb, Q, p, b), p, b)
            if pt is not None:
                return a, bb, pt
    walkers = []
    for _ in range(J):
        a, bb, pt = rerand()
        walkers.append([a, bb, pt, pt[0], 0])
    tab = {}
    adds = 0
    wi = 0
    solved = False
    krec = 0
    limit = 8 * s
    while adds < cap and not solved:
        adds += 1
        w = walkers[wi]
        wi += 1
        if wi == J:
            wi = 0
        idx = (((w[3] * G) & M64) >> 58)
        ia, ib, ipt = incs[idx]
        np = padd(w[2], ipt, p, b)
        na = (w[0] + ia) % r
        nb = (w[1] + ib) % r
        if np is None:
            a, bb, pt = rerand()
            w[0], w[1], w[2], w[3], w[4] = a, bb, pt, pt[0], 0
            continue
        xn = np[0]
        since = w[4] + 1
        if (xn & mask) == 0:
            since = 0
            prev = tab.get(np)
            if prev is None:
                tab[np] = (na, nb)
            else:
                da = (na - prev[0]) % r
                db = (nb - prev[1]) % r
                good = False
                if db != 0:
                    cand = ((-da) % r) * pow(db, r - 2, r) % r
                    if pmul(cand, P, p, b) == Q:
                        good = True; krec = cand
                if good:
                    solved = True
                    break
                a, bb, pt = rerand()
                w[0], w[1], w[2], w[3], w[4] = a, bb, pt, pt[0], 0
                continue
            w[0], w[1], w[2], w[3], w[4] = na, nb, np, xn, since
            continue
        if since > limit:
            a, bb, pt = rerand()
            w[0], w[1], w[2], w[3], w[4] = a, bb, pt, pt[0], 0
            continue
        w[0], w[1], w[2], w[3], w[4] = na, nb, np, xn, since
    fl = (1 if solved else 0) | (2 if solved else 0) | (0 if solved else 4)
    return fl, (adds if solved else cap), krec


def main():
    t0 = time.time()
    doc = json.load(open(find('curves_t2098.json'), encoding='utf-8'))['curves']
    curves = []
    for i, c in enumerate(doc):
        c['idx'] = i; c['k'] = 32
        p, r, b, P = c['p'], c['r'], c['b'], (c['px'], c['py'])
        assert is_prime(p) and is_prime(r)
        assert p == (1 << 32) - c['c']
        assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0
        assert pmul(r, P, p, b) is None
        assert abs((p + 1) - r) <= 2 * math.isqrt(p) + 2
        curves.append(c)
    assert len(curves) == NC
    raw = None
    pth = find('rows_t2098.bin.lzma.b64')
    if os.path.exists(pth):
        raw = lzma.decompress(base64.b64decode(open(pth, 'rb').read()))
    else:
        # local fallback: row-major rows.bin (flags u8, adds u24, krec u32)
        rm = open(find('rows.bin'), 'rb').read()
        assert len(rm) == NROW * 8
        fl_b = bytearray(NROW); ad_b = bytearray(3 * NROW); kr_b = bytearray(4 * NROW)
        for i in range(NROW):
            fl_b[i] = rm[i * 8]
            ad_b[i * 3:i * 3 + 3] = rm[i * 8 + 1:i * 8 + 4]
            kr_b[i * 4:i * 4 + 4] = rm[i * 8 + 4:i * 8 + 8]
        raw = b'T2098C1\n' + bytes(fl_b) + bytes(ad_b) + bytes(kr_b)
    assert raw is not None and raw[:8] == b'T2098C1\n' and len(raw) == 8 + 8 * NROW, ('rows size', len(raw) if raw else None)
    FL = raw[8:8 + NROW]
    AD = raw[8 + NROW:8 + 4 * NROW]
    KR = raw[8 + 4 * NROW:8 + 8 * NROW]
    bad_flag = bad_scalar = bad_inv = 0
    solved_tot = cens_tot = 0
    cmean = [[[0.0] * NC for _ in range(len(JS))] for _ in range(len(US))]
    csolved = [[[0] * NC for _ in range(len(JS))] for _ in range(len(US))]
    idx = 0
    for ui in range(len(US)):
        for ji, J in enumerate(JS):
            for ci, cur in enumerate(curves):
                T0 = math.sqrt(math.pi * cur['r'] / 2.0)
                cap = int(math.floor(20.0 * T0 + 0.5))
                P = (cur['px'], cur['py']); p = cur['p']; b = cur['b']; r = cur['r']
                tot = 0; nsv = 0
                for si in range(NS):
                    fl = FL[idx]
                    ad = AD[idx * 3] | (AD[idx * 3 + 1] << 8) | (AD[idx * 3 + 2] << 16)
                    kr = KR[idx * 4] | (KR[idx * 4 + 1] << 8) | (KR[idx * 4 + 2] << 16) | (KR[idx * 4 + 3] << 24)
                    idx += 1
                    solved = fl & 1; ver = (fl >> 1) & 1; cen = (fl >> 2) & 1
                    if fl != 3 or ad > cap or ad <= 0:
                        bad_flag += 1
                    if solved:
                        solved_tot += 1; nsv += 1
                        n = 1 + Rng(seedof(ui, ji, ci, si)).below(r - 1)
                        if kr != n:
                            bad_scalar += 1
                        else:
                            kp = pmul(kr, P, p, b)
                            qp = pmul(n, P, p, b)
                            if kp is None or qp is None or kp != qp:
                                bad_scalar += 1
                    else:
                        cens_tot += 1
                    tot += ad
                cmean[ui][ji][ci] = tot / NS
                csolved[ui][ji][ci] = nsv
    # cells
    qcells = {}
    for ui, u in enumerate(US):
        T0s = [math.sqrt(math.pi * curves[ci]['r'] / 2.0) for ci in range(NC)]
        ss = [1 << round(math.log2(max(u * math.sqrt(curves[ci]['r']), 2.0))) for ci in range(NC)]
        c1T0 = [cmean[ui][0][ci] / T0s[ci] for ci in range(NC)]
        comp = sum(csolved[ui][ji][ci] for ji in range(len(JS)) for ci in range(NC)) / float(len(JS) * NC * NS)
        qv = {}
        lat = {}
        for ji in range(1, len(JS)):
            J = JS[ji]
            qv[J] = [(cmean[ui][ji][ci] - cmean[ui][0][ci]) / ((J - 1) * ss[ci]) for ci in range(NC)]
            lat[J] = sum((J - 1) * ss[ci] / T0s[ci] for ci in range(NC)) / NC
        qcells[ui] = (qv, c1T0, comp, ss[0], lat)
    rng = random.Random(BSEED)
    boots = [[rng.randrange(NC) for _ in range(NC)] for _ in range(BOOT)]
    cis = {}
    for ui in range(len(US)):
        qv, c1T0, comp, s0, lat = qcells[ui]
        for J, arr in qv.items():
            b = sorted(sum(arr[j] for j in idx) / NC for idx in boots)
            cis[(ui, J, 'q')] = (pct(b, 0.025), pct(b, 0.975))
        b = sorted(sum(c1T0[j] for j in idx) / NC for idx in boots)
        cis[(ui, 0, 'c1')] = (pct(b, 0.025), pct(b, 0.975))
    # verdict per T-2098
    smallest_u = [0, 1]
    support_cells = [(ui, J) for ui in smallest_u for J in JS[1:]]
    passes = []
    for ui, J in support_cells:
        ci = cis[(ui, J, 'q')]
        passes.append((ci[0] <= 1.0 <= ci[1]) and not (ci[0] <= 0.5 <= ci[1]))
    any_excl1 = any(not (cis[(ui, J, 'q')][0] <= 1.0 <= cis[(ui, J, 'q')][1]) for ui, J in support_cells)
    all_cont05 = all(cis[(ui, J, 'q')][0] <= 0.5 <= cis[(ui, J, 'q')][1] for ui, J in support_cells)
    trend_ok = {}
    for J in JS[1:]:
        qs = [sum(qcells[ui][0][J]) / NC for ui in range(len(US))]
        trend_ok[J] = (qs[0] > qs[1] > qs[2])
    decreasing_trend = all(trend_ok.values())
    supports = all(passes) and decreasing_trend
    refutes = any_excl1 or all_cont05
    verdict = 'supports' if supports else ('refutes' if refutes else 'inconclusive')
    # minimum detectable latency: smallest latency/T0 among stripped smallest-u cells whose q CI excludes 0.5
    resolved_lat = []
    for ui, J in support_cells:
        ci = cis[(ui, J, 'q')]
        if not (ci[0] <= 0.5 <= ci[1]):
            resolved_lat.append((qcells[ui][4][J], J, US[ui], sum(qcells[ui][0][J]) / NC, ci))
    resolved_lat.sort()
    min_detect = resolved_lat[0][0] if resolved_lat else None
    # replica sample: curve 0, seed 0, (ui=2,J=32), (ui=0,J=512), (ui=1,J=128), (ui=2,J=1)
    rep_specs = [(2, 1), (0, 3), (1, 2), (2, 0)]
    rep_ok = 0
    for ui, ji in rep_specs:
        fl, ad, kr = replica(curves[0], ui, ji, 0)
        ridx = ((ui * len(JS) + ji) * NC + 0) * NS + 0
        rfl = FL[ridx]
        rad = AD[ridx * 3] | (AD[ridx * 3 + 1] << 8) | (AD[ridx * 3 + 2] << 16)
        rkr = KR[ridx * 4] | (KR[ridx * 4 + 1] << 8) | (KR[ridx * 4 + 2] << 16) | (KR[ridx * 4 + 3] << 24)
        if fl == rfl and ad == rad and kr == rkr:
            rep_ok += 1
    ok = (bad_flag == 0 and bad_scalar == 0 and rep_ok == len(rep_specs))
    print('T-2098 verifier: curves certified=20 rows=%d solved=%d scalar_verified=%d bad_flags=%d bad_scalars=%d replica=%d/%d' % (
        NROW, solved_tot, NROW - bad_scalar, bad_flag, bad_scalar, rep_ok, len(rep_specs)))
    print('u s comp C1/T0 [CI] | q J=32,128,512 [CI] | latency (J-1)s/T0')
    for ui, u in enumerate(US):
        qv, c1T0, comp, s0, lat = qcells[ui]
        c1 = sum(c1T0) / NC; c1ci = cis[(ui, 0, 'c1')]
        parts = []
        for J in JS[1:]:
            qm = sum(qv[J]) / NC; ci = cis[(ui, J, 'q')]
            parts.append('J%d %.3f[%.3f,%.3f]' % (J, qm, ci[0], ci[1]))
        latstr = ' '.join('J%d %.4f' % (J, lat[J]) for J in JS[1:])
        print('u=%-9s s=%4d comp=%.4f C1/T0=%.3f[%.3f,%.3f] | %s | %s' % ('%.7f' % u, s0, comp, c1, c1ci[0], c1ci[1], ' '.join(parts), latstr))
    print('trend strict decreasing (q(1/1024)>q(1/512)>q(1/256)):', trend_ok)
    print('support cells passing (CI contains 1, excludes 0.5):', sum(passes), '/', len(passes), 'any_excl1=', any_excl1, 'all_cont05=', all_cont05)
    print('min detectable latency (J-1)s/T0 among stripped smallest-u cells:', min_detect, resolved_lat[:1])
    print('verdict:', verdict, 'supports=', supports, 'refutes=', refutes)
    print('verifier_seconds=%.2f' % (time.time() - t0))

    def r3(x): return round(x, 3)
    def r4(x): return round(x, 4)
    def rl(v, nd=3): return [round(v[0], nd), round(v[1], nd)]
    final = {
        'task': 'T-2098', 'ok': ok, 'curves_certified': 20, 'rows': NROW, 'solved': solved_tot, 'censored': cens_tot,
        'scalar_verified_by_verifier': NROW - bad_scalar, 'bad_flags': bad_flag, 'bad_scalars': bad_scalar,
        'replica_ok': rep_ok, 'replica_n': len(rep_specs),
        'support_cells_passing': sum(passes), 'support_cells': len(passes),
        'any_smallest_u_ci_excludes_1': any_excl1, 'all_smallest_u_cis_contain_0_5': all_cont05,
        'trend_decreasing': trend_ok, 'verdict': verdict,
        'min_detectable_latency_over_T0': min_detect,
        'cells': {},
        'verifier_seconds': round(time.time() - t0, 2),
    }
    for ui, u in enumerate(US):
        qv, c1T0, comp, s0, lat = qcells[ui]
        d = {'u': u, 's': s0, 'completion': r3(comp), 'C1_over_T0': [r3(sum(c1T0) / NC), rl(cis[(ui, 0, 'c1')])], 'q': {}}
        for J in JS[1:]:
            d['q']['J%d' % J] = [r3(sum(qv[J]) / NC), rl(cis[(ui, J, 'q')]), r4(lat[J])]
        final['cells']['u%.7f' % u] = d
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('cells', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
