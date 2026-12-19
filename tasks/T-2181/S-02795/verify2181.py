#!/usr/bin/env python3
"""T-2181 verifier (stdlib only, no peer code executed). Reads rows2181.lzma.b85
(fresh from-scratch engine rho2181.rs outputs on ten 36-bit S-02372 curves + T-1941
comparison values decoded as data from S-02758) and recomputes everything."""
import base64, json, lzma, math, os, random, struct, sys, time
B = 4000
SEED = 21812026

def isprime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d & 1 == 0:
        d >>= 1; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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
    R = None; A = P
    while k:
        if k & 1: R = eadd(R, A, p)
        k >>= 1
        if k: A = eadd(A, A, p)
    return R

def pct(v, q):
    v = sorted(v); n = len(v); x = (n - 1) * q
    lo = int(math.floor(x)); hi = int(math.ceil(x))
    return v[lo] if lo == hi else v[lo] + (v[hi] - v[lo]) * (x - lo)

def main():
    t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__))
    raw = open(os.path.join(here, 'rows2181.lzma.b85'), 'r', encoding='ascii').read()
    header, rest = raw.split('\n', 1)
    assert header.startswith('#META ')
    M = json.loads(header[6:])
    buf = lzma.decompress(base64.b85decode(''.join(rest.split())))
    assert len(buf) == 18000 * 8 and len(M['cells']) == 18
    cells = [tuple(c) for c in M['cells']]
    # certify ten curves
    cerr = []
    for cv in M['curves']:
        p, r, P, b = cv['p'], cv['r'], (cv['Px'], cv['Py']), cv['b']
        if not (isprime(p) and isprime(r)): cerr.append((cv['cidx'], 'prime'))
        if r.bit_length() != 36 or (p + 1) != 6 * r: cerr.append((cv['cidx'], 'bit/order'))
        if (P[1] * P[1] - (P[0] ** 3 + b)) % p != 0: cerr.append((cv['cidx'], 'oncurve'))
        if emul(r, P, p) is not None: cerr.append((cv['cidx'], 'rP'))
    # decode 18000 records and group per cell/curve
    vals = {c: {i: [] for i in range(10)} for c in cells}
    adds = {c: 0 for c in cells}; caps = {c: 0 for c in cells}; bad = 0
    pos = 0; nrec = 0
    for ci, cell in enumerate(cells):
        for curve in range(10):
            for sess in range(100):
                cv, ss, ad, fl = struct.unpack_from('<BHIB', buf, pos); pos += 8; nrec += 1
                if cv != curve or not (fl & 2) or not (fl & 4) or (fl & 1) or (fl & 8): bad += 1
                vals[cell][curve].append(ss); adds[cell] += ad
    assert pos == len(buf) and nrec == 18000
    # cluster bootstrap over the 10 curves, seed fixed
    rng = random.Random(SEED)
    picks = [[rng.randrange(10) for _ in range(10)] for _ in range(B)]
    our = {}; peer = {}
    for c in cells:
        oc = [sum(vals[c][i]) / (len(vals[c][i]) * 2048.0) for i in range(10)]
        key = '%d_%d_%s' % c
        pc = M['peer_curve_means'][key]
        our[c] = oc; peer[c] = pc
    out_cells = {}; ov_ci = 0; ov_point = 0; ov_report = 0
    log_boot = [[0.0] * B for _ in range(1)]
    # accumulate per-draw cell geometric mean ratio paired by resampled curve indices
    draw_logs = [0.0] * B
    for c in cells:
        oc = our[c]; pc = peer[c]; key = '%d_%d_%s' % c
        om = sum(oc) / 10.0; pm = sum(pc) / 10.0
        ob = [sum(oc[i] for i in p) / 10.0 for p in picks]
        pb = [sum(pc[i] for i in p) / 10.0 for p in picks]
        oci = [pct(ob, .025), pct(ob, .975)]
        pci = [pct(pb, .025), pct(pb, .975)]
        overlap = max(oci[0], pci[0]) <= min(oci[1], pci[1])
        point_in = oci[0] <= pm <= oci[1]
        rep = M['peer_report_value'][key]
        rep_in = oci[0] <= rep <= oci[1]
        ov_ci += int(overlap); ov_point += int(point_in); ov_report += int(rep_in)
        ratio = om / pm
        for b in range(B):
            draw_logs[b] += math.log((sum(oc[i] for i in picks[b]) / 10.0) / (sum(pc[i] for i in picks[b]) / 10.0))
        out_cells[key] = dict(ours=round(om, 6), ours_ci=[round(oci[0], 6), round(oci[1], 6)],
                              peer=round(pm, 6), peer_ci=[round(pci[0], 6), round(pci[1], 6)],
                              peer_report=rep, ratio=round(ratio, 5),
                              ci_overlap=overlap, point_in_our_ci=point_in)
    geo = math.exp(sum(math.log(out_cells[k]['ratio']) for k in out_cells) / 18.0)
    boot_geo = sorted(math.exp(x / 18.0) for x in draw_logs)
    pooled_ci = [pct(boot_geo, .025), pct(boot_geo, .975)]
    contains = pooled_ci[0] <= 1.0 <= pooled_ci[1]
    if ov_ci >= 16 and contains: verdict = 'supports'
    elif ov_ci <= 10 or not contains: verdict = 'refutes'
    else: verdict = 'inconclusive'
    if ov_point >= 16 and contains: strict = 'supports'
    elif ov_point <= 10 or not contains: strict = 'refutes'
    else: strict = 'inconclusive'
    summary = dict(task='T-2181', curves_certified=len(M['curves']) - len({e[0] for e in cerr}),
                   curve_errors=cerr[:3], records=nrec, bad_flags=bad,
                   cells_overlap_ci=ov_ci, cells_point_in_our_ci=ov_point,
                   cells_report_value_in_our_ci=ov_report,
                   pooled_geo_ratio=round(geo, 5), pooled_ratio_ci=[round(pooled_ci[0], 5), round(pooled_ci[1], 5)],
                   verdict=verdict, pre_registered_strict_verdict=strict,
                   verify_seconds=round(time.time() - t0, 2))
    final = dict(task='T-2181', verdict=verdict, cells_overlap_ci=ov_ci, cells_point_in_our_ci=ov_point,
                 pooled_geo_ratio=round(geo, 5), pooled_ratio_ci=[round(pooled_ci[0], 5), round(pooled_ci[1], 5)],
                 pre_registered_strict_verdict=strict, curves_certified=summary['curves_certified'],
                 records=nrec, bad_flags=bad, verify_seconds=summary['verify_seconds'])
    full = dict(summary=summary, cells=out_cells)
    sys.stdout.write(json.dumps(full, ensure_ascii=True, separators=(',', ':')) + '\n')
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(final, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000
    sys.stdout.write(last + '\n')

if __name__ == '__main__':
    main()
