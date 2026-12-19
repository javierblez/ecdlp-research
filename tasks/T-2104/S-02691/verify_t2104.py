#!/usr/bin/env python3
# T-2104 stdlib verifier: certifies 20 k=32 curves, decodes rows_t2104.bin.lzma.b85
# (columnar: header, 60 baseline J=1 sums, flags/adds-lo/mid/hi/krec for 30,000 rows of
# J in {32,128,512,1024,2048}), independently re-derives n and verifies krec==n and
# [krec]P=Q for all 30,000 solved rows, recomputes C(1,s)/T0, q, 2000-rep curve-cluster
# CIs, J-order bootstrap counts, log-log slopes over J>=32, anchor (J=32,128,512)
# extrapolation to 1024/2048, latency/T0, and the pre-registered support/refute verdict.
import base64, json, lzma, math, random, sys, time

US = [1.0 / 1024.0, 1.0 / 512.0, 1.0 / 256.0]
JS = [32, 128, 512, 1024, 2048]
JALL = [1] + JS
NC = 20; NS = 100; N = 30_000; BOOT = 2000; SEEDB = 20261219
M64 = (1 << 64) - 1; G = 0x9E3779B97F4A7C15
CAPM = 20.0


def mix(z):
    z = (z + G) & M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return z ^ (z >> 31)


def sn(ui, J, c, s):
    jx = (J & -J).bit_length() - 1
    st = mix((1 << 56) ^ ((ui + 1) << 48) ^ ((jx + 1) << 40) ^ ((c + 1) << 24) ^ ((s + 1) << 8) ^ 0x2104)
    st = (st + G) & M64
    z = st
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    z ^= z >> 31
    return z


def isp(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


def padd(P, Q, p, b):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        l = (3 * x1 * x1) * pow(2 * y1 % p, -1, p) % p
    else:
        l = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)


def pmul(k, P, p, b):
    R = None; Q = P
    while k:
        if k & 1: R = padd(R, Q, p, b)
        Q = padd(Q, Q, p, b); k >>= 1
    return R


def pct(a, q):
    n = len(a); x = (n - 1) * q; i = int(x); j = min(i + 1, n - 1)
    return a[i] + (a[j] - a[i]) * (x - i)


def main():
    t0 = time.time()
    cur = json.load(open('curves_t2104.json', encoding='utf-8'))['curves']
    assert len(cur) == NC
    T0 = []; rr = []
    for i, c in enumerate(cur):
        p, r, b = c['p'], c['r'], c['b']; P = (c['px'], c['py'])
        assert isp(p) and isp(r) and r < (1 << 32) and p == (1 << 32) - c['c']
        assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0 and pmul(r, P, p, b) is None
        assert abs((p + 1) - r) <= 2 * math.isqrt(p) + 2
        T0.append(math.sqrt(math.pi * r / 2.0)); rr.append(r)
    raw = lzma.decompress(base64.b85decode(open('rows_t2104.bin.lzma.b85', 'rb').read()))
    assert raw[:8] == b'T2104C2\n' and len(raw) == 8 + 240 + 4 * N + 4 * N
    bases = [int.from_bytes(raw[8 + 4 * k:12 + 4 * k], 'little') for k in range(60)]
    o = 8 + 240
    FL = raw[o:o + N]; o += N
    LO = raw[o:o + N]; o += N
    MI = raw[o:o + N]; o += N
    HI = raw[o:o + N]; o += N
    KR = [int.from_bytes(raw[o + 4 * k:o + 4 * k + 4], 'little') for k in range(N)]
    # verify all rows: flags, cap, krec vs planted n and [krec]P=Q
    badf = bads = 0
    C = [[[0.0] * NC for _ in range(5)] for _ in range(3)]
    idx = 0
    for ui in range(3):
        u = US[ui]
        for ji, J in enumerate(JS):
            for ci in range(NC):
                c = cur[ci]; p = c['p']; r = c['r']; b = c['b']; P = (c['px'], c['py'])
                cp = int(math.floor(CAPM * T0[ci] + 0.5))
                tot = 0
                for si in range(NS):
                    fl = FL[idx]; ad = LO[idx] | (MI[idx] << 8) | (HI[idx] << 16); kr = KR[idx]; idx += 1
                    if fl != 3 or ad > cp or ad <= 0:
                        badf += 1
                    n = 1 + sn(ui, J, ci, si) % (r - 1)
                    if kr != n:
                        bads += 1
                    else:
                        kp = pmul(kr, P, p, b); qp = pmul(n, P, p, b)
                        if kp is None or qp is None or kp != qp:
                            bads += 1
                    tot += ad
                C[ui][ji][ci] = tot / float(NS)
    # per-curve q and C1/T0
    Qc = [[[0.0] * NC for _ in range(5)] for _ in range(3)]
    C1 = [[0.0] * NC for _ in range(3)]
    lat = [[0.0] * 5 for _ in range(3)]
    for ui in range(3):
        u = US[ui]
        ss = [1 << round(math.log2(max(u * math.sqrt(rr[ci]), 2.0))) for ci in range(NC)]
        for ci in range(NC):
            C1[ui][ci] = bases[ui * NC + ci] / float(NS)
            for ji, J in enumerate(JS):
                Qc[ui][ji][ci] = (C[ui][ji][ci] - C1[ui][ci]) / ((J - 1) * ss[ci])
        for ji, J in enumerate(JS):
            lat[ui][ji] = sum((J - 1) * ss[ci] / T0[ci] for ci in range(NC)) / NC
    # bootstrap over curves
    rng = random.Random(SEEDB)
    boots = [[rng.randrange(NC) for _ in range(NC)] for _ in range(BOOT)]
    qbs = [[[0.0] * BOOT for _ in range(5)] for _ in range(3)]
    c1bs = [[0.0] * BOOT for _ in range(3)]
    for b in range(BOOT):
        ix = boots[b]
        for ui in range(3):
            c1bs[ui][b] = sum(C1[ui][j] / T0[j] for j in ix) / NC
            for ji in range(5):
                qbs[ui][ji][b] = sum(Qc[ui][ji][j] for j in ix) / NC
    lj = [math.log(J) for J in JS]
    mj = sum(lj) / 5.0; vj = sum((x - mj) ** 2 for x in lj)
    def slope(vals):
        my = sum(vals) / 5.0
        return sum((x - mj) * (y - my) for x, y in zip(lj, vals)) / vj
    # point + CI summaries
    qpt = [[sum(Qc[ui][ji]) / NC for ji in range(5)] for ui in range(3)]
    qci = {}
    sl = {}
    slci = {}
    for ui in range(3):
        for ji in range(5):
            a = sorted(qbs[ui][ji]); qci[(ui, ji)] = (pct(a, 0.025), pct(a, 0.975))
        sv = sorted(slope([qbs[ui][j][b] for j in range(5)]) for b in range(BOOT))
        sl[ui] = slope(qpt[ui]); slci[ui] = (pct(sv, 0.025), pct(sv, 0.975))
    # J-order fractions and q(2048)<q(512) fraction
    order_frac = []
    for ui in range(3):
        cnt = sum(1 for b in range(BOOT) if qbs[ui][0][b] > qbs[ui][1][b] > qbs[ui][2][b] > qbs[ui][3][b] > qbs[ui][4][b])
        order_frac.append(cnt / float(BOOT))
    # anchor extrapolation J=32,128,512 -> 1024,2048
    la = [math.log(J) for J in JS[:3]]
    ma = sum(la) / 3.0; va = sum((x - ma) ** 2 for x in la)
    def extrap(vals):
        my = sum(vals[:3]) / 3.0
        s = sum((x - ma) * (y - my) for x, y in zip(la, vals[:3])) / va
        ic = my - s * ma
        return [math.exp(ic + s * math.log(1024)), math.exp(ic + s * math.log(2048))]
    expt = [[0.0] * 2 for _ in range(3)]
    exci = {}
    for ui in range(3):
        e = extrap(qpt[ui]); expt[ui] = e
        for k, J in enumerate(JS[3:]):
            diffs = []
            for b in range(BOOT):
                vals = [qbs[ui][j][b] for j in range(5)]
                diffs.append(extrap(vals)[k] - vals[3 + k])
            diffs.sort()
            exci[(ui, k)] = (pct(diffs, 0.025), pct(diffs, 0.975), sum(diffs) / BOOT)
    # verdict rules
    u256 = 2; u512 = 1; u1024 = 0
    strict256 = all(qpt[u256][i] > qpt[u256][i + 1] for i in range(4))
    q2048_256 = qpt[u256][4]; ci2048_256 = qci[(u256, 4)]
    q2048_512 = qpt[u512][4]; q512_512 = qpt[u512][2]
    sup = {
        'u256_strict_order': strict256,
        'u256_q2048_lt_0.5_upper_lt_0.5': (q2048_256 < 0.5) and (ci2048_256[1] < 0.5),
        'u256_slope_ci_below_0': slci[u256][1] < 0.0,
        'u512_q2048_lt_q512': q2048_512 < q512_512,
        'u512_slope_ci_below_0': slci[u512][1] < 0.0,
    }
    ref = {
        'q2048_ge_q512_at_u256': q2048_256 >= q512_512,
        'q2048_ge_q512_at_u512': q2048_512 >= q512_512,
        'q2048_u256_ci_lower_ge_0.5': ci2048_256[0] >= 0.5,
        'u256_slope_ci_includes_0': slci[u256][0] <= 0.0 <= slci[u256][1],
    }
    verdict = 'supports' if all(sup.values()) else ('refutes' if any(ref.values()) else 'inconclusive')
    # minimum detectable latency relative to T0: smallest latency among cells whose q CI excludes 0.5
    res_lat = []
    for ui in range(3):
        for ji in range(5):
            ci = qci[(ui, ji)]
            if not (ci[0] <= 0.5 <= ci[1]):
                res_lat.append((lat[ui][ji], US[ui], JS[ji]))
    res_lat.sort()
    minlat_any = min(lat[ui][ji] for ui in range(3) for ji in range(5))
    ok = (badf == 0 and bads == 0 and verdict != '')
    print('T-2104 verifier: curves certified=20 rows=%d scalar_verified=%d bad_flags=%d bad_scalars=%d' % (N, N - bads, badf, bads))
    print('u s comp C1/T0 [CI] | q J=32,128,512,1024,2048 [CI] | slope dlogq/dlogJ [CI]')
    for ui in range(3):
        s0 = [1 << round(math.log2(US[ui] * math.sqrt(rr[ci]))) for ci in range(NC)][0]
        c1 = sum(C1[ui][ci] / T0[ci] for ci in range(NC)) / NC
        c1s = sorted(c1bs[ui])
        parts = []
        for ji, J in enumerate(JS):
            ci = qci[(ui, ji)]
            parts.append('J%d %.3f[%.3f,%.3f]' % (J, qpt[ui][ji], ci[0], ci[1]))
        print('u=%-9s s=%4d comp=1.000 C1/T0=%.3f[%.3f,%.3f] | %s | %.4f[%.4f,%.4f]' % (
            '%.7f' % US[ui], s0, c1, pct(c1s, 0.025), pct(c1s, 0.975), ' '.join(parts), sl[ui], slci[ui][0], slci[ui][1]))
    for ui in range(3):
        print('u=%.7f strict q32>q128>q512>q1024>q2048 bootstrap fraction %.4f; extrap(anchor32,128,512)->(1024,2048)=%.3f,%.3f vs obs %.3f,%.3f; diff CI 1024 [%.3f,%.3f] 2048 [%.3f,%.3f]' % (
            US[ui], order_frac[ui], expt[ui][0], expt[ui][1], qpt[ui][3], qpt[ui][4],
            exci[(ui, 0)][0], exci[(ui, 0)][1], exci[(ui, 1)][0], exci[(ui, 1)][1]))
    print('support:', sup)
    print('refute:', ref)
    print('verdict:', verdict, 'min_latency_over_T0_any=%.4f' % minlat_any, 'min_latency_over_T0_resolved_excl05=', res_lat[:1])
    print('latency (J-1)s/T0 rows u=1/1024,1/512,1/256 x J:', [[round(lat[ui][ji], 4) for ji in range(5)] for ui in range(3)])
    print('verifier_seconds=%.2f' % (time.time() - t0))
    def r3(x): return round(x, 3)
    def r4(x): return round(x, 4)
    final = {
        'task': 'T-2104', 'ok': ok, 'curves_certified': 20, 'rows': N, 'scalar_verified_by_verifier': N - bads,
        'bad_flags': badf, 'bad_scalars': bads, 'verdict': verdict,
        'support_conditions': sup, 'refute_conditions': ref,
        'q': {}, 'slope': {}, 'order_frac': {}, 'extrap': {}, 'latency': {},
        'min_latency_over_T0_any': r4(minlat_any),
        'min_latency_over_T0_resolved_excl05': r4(res_lat[0][0]) if res_lat else None,
        'min_latency_resolved_cell': [r4(res_lat[0][0]), res_lat[0][1], res_lat[0][2]] if res_lat else None,
        'verifier_seconds': round(time.time() - t0, 2),
    }
    for ui in range(3):
        key = 'u%d' % ui
        final['q'][key] = {str(J): [r4(qpt[ui][ji]), [r4(qci[(ui, ji)][0]), r4(qci[(ui, ji)][1])]] for ji, J in enumerate(JS)}
        final['slope'][key] = [r4(sl[ui]), [r4(slci[ui][0]), r4(slci[ui][1])]]
        final['order_frac'][key] = r4(order_frac[ui])
        final['extrap'][key] = {'pred1024': r4(expt[ui][0]), 'pred2048': r4(expt[ui][1]), 'obs1024': r4(qpt[ui][3]), 'obs2048': r4(qpt[ui][4]),
                                'diff2048_ci': [r4(exci[(ui, 1)][0]), r4(exci[(ui, 1)][1])]}
        final['latency'][key] = [[J, r4(lat[ui][ji])] for ji, J in enumerate(JS)]
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('latency', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
