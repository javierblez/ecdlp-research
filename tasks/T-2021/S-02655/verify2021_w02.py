#!/usr/bin/env python3
"""T-2021 verifier (w02-7395): stdlib only. Reads rows2021_w02.zlib.b64 (curves, targets, 2100 rows).
Certifies all 10 40-bit j=0 curves and 300 targets, verifies every row's recovered scalar [k]P=Q,
recomputes per-w mean increments, per-walker delay, owed/paid DP counts, log-log slopes and
paired-seed / curve-cluster bootstrap 95% CIs, and prints full JSON plus last line
ECDLP_RESULT_JSON: {...} (<6 KB)."""
import json, zlib, base64, math, random, os, sys, time
R = 4000; SEED = 20211219
WS = [2, 4, 8, 16, 32, 64, 128]; ARMS = ['S', 'Dpriv', 'Dpair']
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
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)
def emul(k, P, p):
    Rr = None; A = P
    while k:
        if k & 1: Rr = eadd(Rr, A, p)
        k >>= 1
        if k: A = eadd(A, A, p)
    return Rr
def main():
    t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__))
    D = json.loads(zlib.decompress(base64.b64decode(open(os.path.join(here, 'rows2021_w02.zlib.b64'), 'rb').read())).decode())
    C = D['curves']; T = D['targets']; rows = D['rows']
    cerr = []
    for ci, cv in enumerate(C):
        p, r, b = cv['p'], cv['r'], cv['b']; P = tuple(cv['P'])
        if not (is_prime(p) and is_prime(r)): cerr.append((ci, 'prime'))
        if p.bit_length() != 40 or r.bit_length() != 40: cerr.append((ci, 'bits'))
        if (P[1] * P[1] - (P[0] ** 3 + b)) % p != 0: cerr.append((ci, 'oncurve'))
        if emul(r, P, p) is not None: cerr.append((ci, 'order'))
        if cv.get('cofactor') != 1: cerr.append((ci, 'cofactor'))
        if pow(cv['beta'], 3, p) != 1 or cv['beta'] == 1: cerr.append((ci, 'beta'))
        if (cv['lam'] * cv['lam'] + cv['lam'] + 1) % r != 0: cerr.append((ci, 'lam'))
        if emul(cv['lam'], P, p) != (cv['beta'] * P[0] % p, P[1]): cerr.append((ci, 'phi'))
    terr = []; tmap = {}
    for ci, ti, n, Q in T:
        p = C[ci]['p']
        if not (1 <= n < C[ci]['r']): terr.append((ci, ti, 'range'))
        if emul(n, tuple(C[ci]['P']), p) != tuple(Q): terr.append((ci, ti, 'nP'))
        tmap[(ci, ti)] = (n, tuple(Q))
    rerr = 0; scalars_ok = 0
    seen = set()
    for row in rows:
        w, idx, ci = row[0], row[1], row[2]
        if w not in WS or not (0 <= idx < 300) or ci != idx // 30 or (w, idx) in seen: rerr += 1
        seen.add((w, idx))
        k = row[15]
        n, Q = tmap[(ci, idx % 30)]
        if k != n or emul(k, tuple(C[ci]['P']), C[ci]['p']) != Q: rerr += 1
        else: scalars_ok += 1
        if row[16] != 0 or row[17] != 1: rerr += 1
    ok_rows = len(rows); capped_total = sum(r[16] for r in rows)
    # build arrays
    inc = {a: [[0] * 300 for _ in WS] for a in ARMS}
    nev = {a: [[0] * 300 for _ in WS] for a in ARMS}
    dps = {a: [[0] * 300 for _ in WS] for a in ARMS}
    for r in rows:
        wi = WS.index(r[0]); idx = r[1]
        inc['S'][wi][idx] = r[4] - r[3]; nev['S'][wi][idx] = r[5]; dps['S'][wi][idx] = r[6]
        inc['Dpriv'][wi][idx] = r[8] - r[7]; nev['Dpriv'][wi][idx] = r[9]; dps['Dpriv'][wi][idx] = r[10]
        inc['Dpair'][wi][idx] = r[12] - r[11]; nev['Dpair'][wi][idx] = r[13]; dps['Dpair'][wi][idx] = r[14]
    def mean(x): return sum(x) / len(x)
    def median(x):
        y = sorted(x); n = len(y); return y[n // 2] if n % 2 else (y[n // 2 - 1] + y[n // 2]) / 2
    def slope(ms, ws=WS):
        xs = [math.log(w) for w in ws]; ys = [math.log(m) for m in ms]
        mx = sum(xs) / len(xs); my = sum(ys) / len(ys)
        return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    M = {a: [mean(inc[a][wi]) for wi in range(7)] for a in ARMS}
    MD = {a: [median(inc[a][wi]) for wi in range(7)] for a in ARMS}
    SL = {a: slope(M[a]) for a in ARMS}; SLD = {a: slope(MD[a]) for a in ARMS}
    delay = {a: [M[a][i] / (WS[i] * (2 ** 14 - 2 ** 10)) for i in range(7)] for a in ARMS}
    never = {a: [mean(nev[a][wi]) for wi in range(7)] for a in ARMS}
    nshare = {a: [never[a][i] / WS[i] for i in range(7)] for a in ARMS}
    paid = {a: [WS[i] - never[a][i] for i in range(7)] for a in ARMS}
    pdps = {a: [mean(dps[a][wi]) for wi in range(7)] for a in ARMS}
    # bootstrap
    rng = random.Random(SEED); B = R
    boot = {a: [] for a in ARMS}; diffs = {'Dpriv-S': [], 'Dpair-S': []}
    for _ in range(B):
        samp = [rng.randrange(300) for _ in range(300)]
        ms = {a: [sum(inc[a][wi][i] for i in samp) / 300 for wi in range(7)] for a in ARMS}
        sl = {a: slope(ms[a]) for a in ARMS}
        for a in ARMS: boot[a].append(sl[a])
        diffs['Dpriv-S'].append(sl['Dpriv'] - sl['S']); diffs['Dpair-S'].append(sl['Dpair'] - sl['S'])
    bootc = {a: [] for a in ARMS}; diffc = {'Dpriv-S': [], 'Dpair-S': []}
    for _ in range(B):
        samp = []
        for _ in range(10):
            c = rng.randrange(10); samp += list(range(c * 30, c * 30 + 30))
        ms = {a: [sum(inc[a][wi][i] for i in samp) / 300 for wi in range(7)] for a in ARMS}
        sl = {a: slope(ms[a]) for a in ARMS}
        for a in ARMS: bootc[a].append(sl[a])
        diffc['Dpriv-S'].append(sl['Dpriv'] - sl['S']); diffc['Dpair-S'].append(sl['Dpair'] - sl['S'])
    def ci(v):
        v = sorted(v); n = len(v)
        return [round(v[int(0.025 * n)], 4), round(v[int(0.975 * n)], 4)]
    out = dict(task='T-2021', curves_certified=len(C) - len({e[0] for e in cerr}), curve_errors=cerr[:5], targets_verified=len(T) - len({(e[0], e[1]) for e in terr}), target_errors=terr[:5],
               rows=len(rows), ok_rows=ok_rows, scalars_verified=scalars_ok, row_errors=rerr, capped_total=capped_total,
               slopes={a: round(SL[a], 4) for a in ARMS}, median_slopes={a: round(SLD[a], 4) for a in ARMS},
               paired_ci={a: ci(boot[a]) for a in ARMS}, cluster_ci={a: ci(bootc[a]) for a in ARMS},
               diff_paired={k: ci(v) for k, v in diffs.items()}, diff_cluster={k: ci(v) for k, v in diffc.items()},
               slopes_w64={a: round(slope(M[a][:6], WS[:6]), 4) for a in ARMS},
               local_64_128={a: round(math.log(M[a][6] / M[a][5]) / math.log(2), 3) for a in ARMS},
               mean_incr={a: [round(x) for x in M[a]] for a in ARMS}, median_incr={a: [round(x) for x in MD[a]] for a in ARMS},
               delay={a: [round(x, 3) for x in delay[a]] for a in ARMS}, never14={a: [round(x, 2) for x in never[a]] for a in ARMS},
               never14_share={a: [round(x, 4) for x in nshare[a]] for a in ARMS}, paid_walkers={a: [round(x, 2) for x in paid[a]] for a in ARMS},
               mean_dps14={a: [round(x, 1) for x in pdps[a]] for a in ARMS}, ws=WS, verify_seconds=round(time.time() - t0, 2))
    exp = dict(task='T-2021', curves_certified=out['curves_certified'], curve_errors=len(cerr), targets_verified=out['targets_verified'], target_errors=len(terr),
               rows=out['rows'], ok_rows=ok_rows, scalars_verified=scalars_ok, row_errors=rerr, capped_total=capped_total,
               slopes=out['slopes'], paired_ci=out['paired_ci'], cluster_ci=out['cluster_ci'], diff_paired=out['diff_paired'], diff_cluster=out['diff_cluster'],
               mean_incr_S=out['mean_incr']['S'], mean_incr_Dpriv=out['mean_incr']['Dpriv'], mean_incr_Dpair=out['mean_incr']['Dpair'],
               never14_w128=dict(S=out['never14']['S'][6], Dpriv=out['never14']['Dpriv'][6], Dpair=out['never14']['Dpair'][6]),
               delay_w128=dict(S=out['delay']['S'][6], Dpriv=out['delay']['Dpriv'][6], Dpair=out['delay']['Dpair'][6]),
               dps14_w128=dict(S=out['mean_dps14']['S'][6], Dpriv=out['mean_dps14']['Dpriv'][6], Dpair=out['mean_dps14']['Dpair'][6]))
    sys.stdout.write(json.dumps(out, ensure_ascii=True, separators=(',', ':')) + '\n')
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(exp, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000, len(last)
    sys.stdout.write(last + '\n')
if __name__ == '__main__':
    main()
