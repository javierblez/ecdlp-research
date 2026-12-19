#!/usr/bin/env python3
"""T-2066 stdlib verifier: certifies 60 curves, decodes 36,000 packed rows,
recomputes completion, curve-averaged mean additions/T0 and the normalized
detection-latency difference q = (C(J,s)-C(1,s))/((J-1)*s) with curve-cluster
bootstrap CIs, tests q=0.5 and the literal D/s=0.5 statement, re-runs a small
Python replica sample, prints final JSON < 6 KB. No peer code imported."""
import base64, json, lzma, math, os, random, struct, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
KS = [24, 28, 32]
US = [1.0 / 64.0, 1.0 / 32.0, 1.0 / 16.0, 1.0 / 8.0, 1.0 / 4.0]
JS = [1, 2, 4, 8, 16, 32]
NC = 20
NS = 20
NROW = len(KS) * len(US) * len(JS) * NC * NS
BOOT = 2000
BSEED = 20261219
G = 0x9E3779B97F4A7C15
M64 = (1 << 64) - 1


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


def seedof(ki, ui, ji, c, s):
    return mix64(((ki + 1) << 56) ^ ((ui + 1) << 48) ^ ((ji + 1) << 40) ^ ((c + 1) << 24) ^ ((s + 1) << 8) ^ 0x2066)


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
    # y^2 = x^3 + b (a = 0)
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


def replica(cur, u_idx, ji, seed_idx):
    # independent Python replica of the Rust engine for one run
    k, p, b, r, px, py = cur['k'], cur['p'], cur['b'], cur['r'], cur['px'], cur['py']
    P = (px, py)
    dpbits = round(math.log2(max(US[u_idx] * math.sqrt(r), 2.0)))
    s = 1 << dpbits
    mask = s - 1
    T0 = math.sqrt(math.pi * r / 2.0)
    cap = int(math.floor(20.0 * T0 + 0.5))
    J = JS[ji]
    rng = Rng(seedof(KS.index(k), u_idx, ji, cur['idx'], seed_idx))
    n = 1 + rng.below(r - 1)
    Q = pmul(n, P, p, b)
    incs = []
    while len(incs) < 64:
        ia = rng.below(r)
        ib = rng.below(r)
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
    limit = 8 * s
    while adds < cap and not solved:
        adds += 1
        w = walkers[wi]
        wi += 1
        if wi == J:
            wi = 0
        idx = (((w[3] * 0x9E3779B97F4A7C15) & M64) >> 58)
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
                        good = True
                if good:
                    solved = True
                else:
                    a, bb, pt = rerand()
                    w[0], w[1], w[2], w[3], w[4] = a, bb, pt, pt[0], 0
                    continue
            if solved:
                break
            w[0], w[1], w[2], w[3], w[4] = na, nb, np, xn, since
            continue
        if since > limit:
            a, bb, pt = rerand()
            w[0], w[1], w[2], w[3], w[4] = a, bb, pt, pt[0], 0
            continue
        w[0], w[1], w[2], w[3], w[4] = na, nb, np, xn, since
    flags = (1 if solved else 0) | (2 if solved else 0) | (0 if solved else 4)
    return flags, (adds if solved else cap)


def main():
    t0 = time.time()
    doc = json.load(open(find('curves_t2066.json'), encoding='utf-8'))
    curves = {}
    for ks, cs in doc.items():
        k = int(ks)
        for ci, c in enumerate(cs):
            c['idx'] = ci
            c['k'] = k
            p, r, b, P = c['p'], c['r'], c['b'], (c['px'], c['py'])
            assert is_prime(p) and is_prime(r), 'primality'
            assert p == (1 << k) - c['c'], 'p=2^k-c'
            assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0, 'P on curve'
            assert pmul(r, P, p, b) is None, '[r]P'
            assert abs((p + 1) - r) <= 2 * math.isqrt(p) + 2, 'Hasse'
            curves[(k, ci)] = c
    assert len(curves) == 60
    raw = None
    for nm, dec in (('rows_t2066.bin.lzma.b64', lambda x: lzma.decompress(base64.b64decode(x))), ('rows.bin', lambda x: x)):
        pth = find(nm)
        if os.path.exists(pth):
            raw = dec(open(pth, 'rb').read())
            break
    assert raw is not None and len(raw) == NROW * 4, ('rows size', len(raw) if raw else None)
    # decode rows
    flags = [0] * NROW
    adds = [0] * NROW
    bad_flag = 0
    bad_cap = 0
    comp = [[[[0] * NC for _ in range(len(JS))] for _ in range(len(US))] for _ in range(len(KS))]
    # curve mean additions per (ki,ui,ji,ci)
    cmean = [[[[0.0] * NC for _ in range(len(JS))] for _ in range(len(US))] for _ in range(len(KS))]
    csolved = [[[[0] * NC for _ in range(len(JS))] for _ in range(len(US))] for _ in range(len(KS))]
    ti = 0
    sol_total = 0
    cen_total = 0
    for ki, k in enumerate(KS):
        for ui in range(len(US)):
            for ji, J in enumerate(JS):
                for ci in range(NC):
                    c = curves[(k, ci)]
                    r = c['r']
                    T0 = math.sqrt(math.pi * r / 2.0)
                    cap = int(math.floor(20.0 * T0 + 0.5))
                    tot = 0
                    nsv = 0
                    for si in range(NS):
                        fl = raw[ti * 4]
                        ad = raw[ti * 4 + 1] | (raw[ti * 4 + 2] << 8) | (raw[ti * 4 + 3] << 16)
                        ti += 1
                        flags[ti - 1] = fl
                        adds[ti - 1] = ad
                        solved = fl & 1
                        ver = (fl >> 1) & 1
                        cens = (fl >> 2) & 1
                        if solved != ver or cens != (1 - solved) or ad > cap or (solved == 0 and ad != cap) or ad <= 0 or (fl >> 3) != 0:
                            bad_flag += 1
                        sol_total += solved
                        cen_total += cens
                        tot += ad
                        nsv += solved
                    cmean[ki][ui][ji][ci] = tot / float(NS)
                    csolved[ki][ui][ji][ci] = nsv
    # cell stats: completion, mean adds/T0 (curve-averaged then across curves), q and raw D/s per curve
    logm = [math.log(m) for m in [1, 2, 4, 8, 16, 32]]
    keep = []
    qcells = {}
    rawDcells = {}
    for ki, k in enumerate(KS):
        for ui in range(len(US)):
            # per-curve T0, s
            T0s = []
            ss = []
            for ci in range(NC):
                r = curves[(k, ci)]['r']
                T0s.append(math.sqrt(math.pi * r / 2.0))
                ss.append(1 << round(math.log2(max(US[ui] * math.sqrt(r), 2.0))))
            # completion & mean T0
            completion = sum(csolved[ki][ui][ji][ci] for ji in range(len(JS)) for ci in range(NC)) / float(len(JS) * NC * NS)
            perJ_comp = [sum(csolved[ki][ui][ji][ci] for ci in range(NC)) / float(NC * NS) for ji in range(len(JS))]
            meanT0 = [sum(cmean[ki][ui][ji][ci] / T0s[ci] for ci in range(NC)) / NC for ji in range(len(JS))]
            qvals = {}
            dvals = {}
            for ji in range(1, len(JS)):
                J = JS[ji]
                qv = [(cmean[ki][ui][ji][ci] - cmean[ki][ui][0][ci]) / ((J - 1) * ss[ci]) for ci in range(NC)]
                dv = [(cmean[ki][ui][ji][ci] - cmean[ki][ui][0][ci]) / ss[ci] for ci in range(NC)]
                qvals[J] = qv
                dvals[J] = dv
            qcells[(k, ui)] = (qvals, ss, T0s, completion, perJ_comp, meanT0, dvals)
    # bootstrap over curves within each k
    rng = random.Random(BSEED)
    boots = {k: [[rng.randrange(NC) for _ in range(NC)] for _ in range(BOOT)] for k in KS}
    cis = {}
    for (k, ui), (qvals, ss, T0s, completion, perJ_comp, meanT0, dvals) in qcells.items():
        idxs = boots[k]
        for J, qv in qvals.items():
            bs = sorted(sum(qv[j] for j in idx) / NC for idx in idxs)
            cis[(k, ui, J, 'q')] = (pct(bs, 0.025), pct(bs, 0.975))
        for J, dv in dvals.items():
            bs = sorted(sum(dv[j] for j in idx) / NC for idx in idxs)
            cis[(k, ui, J, 'd')] = (pct(bs, 0.025), pct(bs, 0.975))
    # per-cell tests
    total_cells = 0
    contain_q05 = 0
    excl_q05 = 0
    contain_d05 = 0
    rows_out = []
    for ki, k in enumerate(KS):
        for ui in range(len(US)):
            qvals, ss, T0s, completion, perJ_comp, meanT0, dvals = qcells[(k, ui)]
            for ji in range(1, len(JS)):
                J = JS[ji]
                qm = sum(qvals[J]) / NC
                dm = sum(dvals[J]) / NC
                qci = cis[(k, ui, J, 'q')]
                dci = cis[(k, ui, J, 'd')]
                total_cells += 1
                cq = qci[0] <= 0.5 <= qci[1]
                cd = dci[0] <= 0.5 <= dci[1]
                contain_q05 += cq
                if not cq:
                    excl_q05 += 1
                contain_d05 += cd
                rows_out.append(dict(k=k, u=US[ui], J=J, completion=completion, q=qm, qci=qci, d=dm, dci=dci,
                                     contains_q05=cq, contains_d05=cd))
    # headline cells J=32 low u and u=1/4
    # J=1 baseline mean additions/T0 per (k,u)
    base_T0 = {}
    for ki, k in enumerate(KS):
        for ui in range(len(US)):
            qvals, ss, T0s, completion, perJ_comp, meanT0, dvals = qcells[(k, ui)]
            base_T0[(k, ui)] = meanT0[0]
    # nonlinearity in J at u=1/4 and u=1/16: fit D_raw/s = qlin*(J-1) + qquad*(J-1)^2 with OLS across J>=2 using cell means
    nonlin = {}
    for k in KS:
        for ui in [0, 2, 4]:
            qvals, ss, T0s, completion, perJ_comp, meanT0, dvals = qcells[(k, ui)]
            xs = []; ys = []
            for J in JS[1:]:
                xs.append(float(J - 1)); ys.append(sum(dvals[J]) / NC)
            n = len(xs)
            X = [[x, x * x] for x in xs]
            # normal equations 2x2
            a11 = sum(x[0] * x[0] for x in X); a12 = sum(x[0] * x[1] for x in X); a22 = sum(x[1] * x[1] for x in X)
            b1 = sum(x[0] * y for x, y in zip(X, ys)); b2 = sum(x[1] * y for x, y in zip(X, ys))
            det = a11 * a22 - a12 * a12
            qlin = (b1 * a22 - b2 * a12) / det
            qquad = (a11 * b2 - a12 * b1) / det
            nonlin[(k, US[ui])] = (qlin, qquad)
    # replica sample: ci=0, seed=0, ui=2 (u=1/16), J in {1,4,16}, k=24,28,32 -> 9 rows
    rep_ok = 0
    rep_n = 0
    for ki, k in enumerate(KS):
        for ji in (0, 2, 4):
            cur = curves[(k, 0)]
            fl, ad = replica(cur, 2, ji, 0)
            idx = (((ki * 5 + 2) * 6 + ji) * 20 + 0) * 20 + 0
            rep_n += 1
            if fl == flags[idx] and ad == adds[idx]:
                rep_ok += 1
    # verdict
    ok = (bad_flag == 0 and bad_cap == 0 and rep_ok == rep_n and sol_total + cen_total == NROW)
    # print table
    print('T-2066 verifier: curves certified=60 rows=%d solved=%d censored=%d bad_flag=%d replica %d/%d' % (
        NROW, sol_total, cen_total, bad_flag, rep_ok, rep_n))
    print('k u s J=1 C/T0 | q=D/((J-1)s) [95CI] for J=2,4,8,16,32 | D/s=0.5 cells')
    for k in KS:
        for ui in range(len(US)):
            qvals, ss, T0s, completion, perJ_comp, meanT0, dvals = qcells[(k, ui)]
            parts = []
            for J in JS[1:]:
                qm = sum(qvals[J]) / NC
                ci = cis[(k, ui, J, 'q')]
                parts.append('%d:%.3f[%.2f,%.2f]' % (J, qm, ci[0], ci[1]))
            print('k=%2d u=%-7s s=%5d C1/T0=%.3f comp=%.3f | %s' % (k, ('%.4f' % US[ui]), ss[0], meanT0[0], perJ_comp[0], ' '.join(parts)))
    print('cells with q CI containing 0.5: %d/%d (excluding: %d); literal D/s CI containing 0.5: %d/%d' % (
        contain_q05, total_cells, excl_q05, contain_d05, total_cells))
    print('J=1 C/T0 by (k,u):', ' '.join('k%d:' % k + ','.join('%.3f' % base_T0[(k, ui)] for ui in range(len(US))) for k in KS))
    print('nonlinear fit D/s = qlin*(J-1)+qquad*(J-1)^2 at u=1/64,1/16,1/4:', ' '.join('k%d,u=%s:(%.4f,%.5f)' % (k, ('%.4f' % u), v[0], v[1]) for (k, u), v in nonlin.items()))
    print('verifier_seconds=%.2f' % (time.time() - t0))

    def r3(x):
        return round(x, 3)
    def r3l(v):
        return [round(v[0], 3), round(v[1], 3)]
    # regime breakdown counts from the per-cell results
    safe_tot = safe_in = q_tot = q_ex = mid_tot = mid_ex = 0
    ml_tot = ml_in = 0
    for r in rows_out:
        if abs(r['u'] - 1.0 / 32.0) < 1e-12 or abs(r['u'] - 1.0 / 16.0) < 1e-12:
            if r['J'] >= 16:
                ml_tot += 1; ml_in += 1 if r['contains_q05'] else 0
        if r['u'] <= 1.0 / 16.0 and r['J'] >= 8:
            safe_tot += 1; safe_in += 1 if r['contains_q05'] else 0
        if abs(r['u'] - 0.25) < 1e-12:
            q_tot += 1; q_ex += 0 if r['contains_q05'] else 1
        if abs(r['u'] - 0.125) < 1e-12:
            mid_tot += 1; mid_ex += 0 if r['contains_q05'] else 1
    verdict = 'refutes' if (excl_q05 > 0 or contain_d05 < total_cells) else 'supports'
    final = {
        'task': 'T-2066', 'ok': ok, 'verdict': verdict, 'curves_certified': 60, 'rows': NROW, 'solved': sol_total, 'censored': cen_total,
        'bad_flag': bad_flag, 'replica_ok': rep_ok, 'replica_n': rep_n,
        'cells': total_cells, 'q_ci_contains_0.5': contain_q05, 'q_ci_excludes_0.5': excl_q05,
        'safe_region_u_le_1_16_J_ge_8_contains': [safe_in, safe_tot],
        'midlow_u_1_32_or_1_16_J_ge_16_contains': [ml_in, ml_tot],
        'u_1_8_q_excludes_0.5': [mid_ex, mid_tot], 'u_1_4_q_excludes_0.5': [q_ex, q_tot],
        'literal_d_over_s_ci_contains_0.5': contain_d05,
        'J1_cost_over_T0': {'k%d' % k: [round(base_T0[(k, ui)], 3) for ui in range(len(US))] for k in KS},
        'nonlin_qlin_qquad': {'k%d_u%.4f' % (k, u): [round(v[0], 4), round(v[1], 5)] for (k, u), v in nonlin.items()},
        'q_J32_by_k': {}, 'q_u_1_16_by_k': {},
        'verifier_seconds': round(time.time() - t0, 2),
    }
    for k in KS:
        arr = []
        for ui in range(len(US)):
            qvals, ss, T0s, completion, perJ_comp, meanT0, dvals = qcells[(k, ui)]
            ci = cis[(k, ui, 32, 'q')]
            arr.append([r3(sum(qvals[32]) / NC), r3(ci[0]), r3(ci[1])])
        final['q_J32_by_k']['k%d' % k] = arr
        arr = []
        for J in JS[1:]:
            qvals, ss, T0s, completion, perJ_comp, meanT0, dvals = qcells[(k, 2)]
            ci = cis[(k, 2, J, 'q')]
            arr.append([J, r3(sum(qvals[J]) / NC), r3(ci[0]), r3(ci[1])])
        final['q_u_1_16_by_k']['k%d' % k] = arr
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('q_u_1_16_by_k', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
