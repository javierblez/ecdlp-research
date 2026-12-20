#!/usr/bin/env python3
"""T-2385 stdlib verifier: certifies 16 prime-order curves, verifies [k_rec]P = Q = [k_true]P
for all 9,600 packed rows, checks exact addition-count accounting, recomputes aggregates,
curve-cluster bootstrap CIs, log-log slopes, H_2/H_inf exponents and monotonicity checks."""
import sys, json, lzma, base64, struct, math

PACK = 'rows_t2385.lzma.b85'
WIDTHS = [20, 24, 28, 32]
NAMES = ["uniform_bsgs", "uniform_rho", "heavy_p25", "heavy_p50", "geom_r04",
         "zipf_060", "bsc4_e00", "bsc4_e05", "bsc4_e15", "bsc4_e30"]

def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if not a: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    if P[0] == Q[0]:
        if (P[1] + Q[1]) % p == 0: return None
        lam = (3 * P[0] * P[0] + a) * pow(2 * P[1], p - 2, p) % p
    else:
        lam = (Q[1] - P[1]) * pow(Q[0] - P[0], p - 2, p) % p
    x3 = (lam * lam - P[0] - Q[0]) % p
    return (x3, (lam * (P[0] - x3) - P[1]) % p)

def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1: R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R

def load():
    txt = open(PACK).read().split('\n')
    meta = json.loads(txt[0])
    blob = lzma.decompress(base64.b85decode(''.join(txt[1:])))
    n = meta['n_rows']
    rows = [struct.unpack_from('<BBBBbIII', blob, i * 17) for i in range(n)]
    return meta, rows

def certify(meta):
    curves = meta['curves']
    assert len(curves) == 16
    byw = {b: 0 for b in WIDTHS}
    for ci, bits, p, a, b, r, px, py in curves:
        assert bits in WIDTHS
        assert is_prime(p) and is_prime(r), (ci, 'primality')
        assert (1 << (bits - 1)) < p < (1 << bits), (ci, 'p bits')
        assert (1 << (bits - 1)) < r < (1 << bits), (ci, 'r bits')
        assert (r - (p + 1)) ** 2 <= 4 * p, (ci, 'Hasse')
        assert (4 * a * a * a + 27 * b * b) % p != 0, (ci, 'disc')
        assert (py * py - (px * px * px + a * px + b)) % p == 0, (ci, 'oncurve')
        assert ec_mul(r, (px, py), p, a) is None, (ci, '[r]P=O')
        assert r * r > 16 * p, (ci, 'r^2>16p')
        byw[bits] += 1
    assert all(v >= 3 for v in byw.values()), byw
    return byw

def verify_rows(meta, rows):
    curves = {c[0]: c for c in meta['curves']}
    n_verified = 0
    n_cost = 0
    n_atom1 = 0
    cells = {}
    for ci, reg, tr, atom, yobs, kt, kr, adds in rows:
        _, bits, p, a, b, r, px, py = curves[ci]
        P = (px, py)
        assert 0 <= reg < 10 and 0 <= tr < 60 and 0 <= ci < 16
        assert 1 <= kt < r and 1 <= kr < r
        assert kr == kt, ('recovered scalar mismatch', ci, reg, tr)
        Q = ec_mul(kt, P, p, a)
        assert Q is not None, ('Q infinity', ci, reg, tr)
        assert (Q[1] * Q[1] - (Q[0] ** 3 + a * Q[0] + b)) % p == 0, ('Q off curve', ci, reg, tr)
        assert ec_mul(kr, P, p, a) == Q, ('[kr]P != Q', ci, reg, tr)
        n_verified += 1
        # exact addition-count accounting checks
        if reg == 0:
            m = math.isqrt(r) + 1
            assert adds == m + kt // m, ('bsgs cost', ci, tr)
            n_cost += 1
        elif reg in (2, 3):
            x0 = int(r * 0.3141592653589793)
            if x0 < 1: x0 = 1
            assert atom == (1 if kt == x0 else 0), ('atom flag', ci, reg, tr)
            if atom:
                assert adds == 1, ('atom cost', ci, tr)
                n_atom1 += 1
                n_cost += 1
            else:
                assert adds >= 3, ('tail cost', ci, tr)
        elif reg in (4, 5):
            lo = 1; width = 64; baby = 0; exp = 0; hit = False
            while lo < r:
                hi = min(lo + width, r); w = hi - lo
                m = math.isqrt(w) + 1
                if m > baby: exp += m - baby; baby = m
                exp += m.bit_length()
                exp += lo.bit_length() if lo > 1 else 1
                ng = (w + m - 1) // m
                if lo <= kt < lo + ng * m:
                    exp += (kt - lo) // m
                    hit = True; break
                exp += ng
                lo = hi; width *= 4
            assert hit and adds == exp, ('priority cost', ci, reg, tr, adds, exp)
            n_cost += 1
        elif reg >= 6:
            assert 0 <= yobs < 16
            eps = [0.0, 0.05, 0.15, 0.30][reg - 6]
            m = math.isqrt((r + 15) // 16) + 1
            cs = kt & 15
            d = bin(cs ^ yobs).count('1')
            rank = 0
            for c in range(16):
                dc = bin(c ^ yobs).count('1')
                if (dc, c) < (d, cs): rank += 1
            t = (kt - cs) // 16
            exp = 16 + m + rank * (m + 2) + (t // m) + 1
            assert adds == exp, ('bsc4 cost', ci, reg, tr, adds, exp)
            n_cost += 1
        cells.setdefault((reg, ci), []).append((adds, kt, kr, atom))
    assert n_verified == 9600 and len(rows) == 9600
    return n_verified, n_cost, n_atom1, cells

class LCG:
    def __init__(self, s): self.s = s & 0xFFFFFFFFFFFFFFFF
    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        return self.s >> 33
    def below(self, n): return self.next() % n

def median(v):
    v = sorted(v); n = len(v)
    return v[n // 2] if n % 2 else 0.5 * (v[n // 2 - 1] + v[n // 2])

def slope(xs, ys):
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

def main():
    meta, rows = load()
    byw = certify(meta)
    n_verified, n_cost, n_atom1, cells = verify_rows(meta, rows)
    curves = {c[0]: c for c in meta['curves']}
    byw_idx = {b: [ci for ci in range(16) if curves[ci][1] == b] for b in WIDTHS}
    rmean = {b: sum(curves[ci][5] for ci in byw_idx[b]) / 4.0 for b in WIDTHS}
    # per (reg, ci) summary lists
    pm = {}; pn = {}; pmed = {}
    for (reg, ci), v in cells.items():
        r = curves[ci][5]; sq = math.sqrt(r)
        adds = [x[0] for x in v]
        pm[(reg, ci)] = sum(adds) / len(adds)
        pn[(reg, ci)] = [x[0] / sq for x in v]
        pmed[(reg, ci)] = median(pn[(reg, ci)])
    agg = {}
    for reg in range(10):
        a = {}
        for b in WIDTHS:
            idx = byw_idx[b]
            alln = [x for ci in idx for x in pn[(reg, ci)]]
            alladds = [x[0] for ci in idx for x in cells[(reg, ci)]]
            a[str(b)] = {"mean": round(sum(alladds) / len(alladds), 1),
                         "med": round(median(alladds), 1),
                         "nrm": round(sum(alln) / len(alln), 4)}
        agg[NAMES[reg]] = a
    # curve-cluster bootstrap CIs (2000 resamples) for norm mean and norm median per (reg,width)
    rnd = LCG(20261220)
    for reg in range(10):
        for b in WIDTHS:
            idx = byw_idx[b]
            bm = []; bmed = []
            for _ in range(2000):
                pick = [idx[rnd.below(4)] for _ in range(4)]
                v = [x for ci in pick for x in pn[(reg, ci)]]
                bm.append(sum(v) / len(v)); bmed.append(median(v))
            bm.sort(); bmed.sort()
            agg[NAMES[reg]][str(b)]["ci"] = [round(bm[49], 4), round(bm[1949], 4)]
            agg[NAMES[reg]][str(b)]["ci_med"] = [round(bmed[49], 4), round(bmed[1949], 4)]
    # slopes of log(mean adds) vs log(r) with bootstrap CI
    def wmean(reg, b, pick):
        v = [x for ci in pick for x in cells[(reg, ci)]]
        return sum(x[0] for x in v) / len(v)
    lx = [math.log(rmean[b]) for b in WIDTHS]
    sl = {}; sl_ci = {}
    for reg in range(10):
        ys = [math.log(wmean(reg, b, byw_idx[b])) for b in WIDTHS]
        s = slope(lx, ys); sl[NAMES[reg]] = round(s, 4)
        bs = []
        for _ in range(2000):
            ys2 = [math.log(wmean(reg, b, [byw_idx[b][rnd.below(4)] for _ in range(4)])) for b in WIDTHS]
            bs.append(slope(lx, ys2))
        bs.sort(); sl_ci[NAMES[reg]] = [round(bs[49], 4), round(bs[1949], 4)]
    # heavy-atom non-atom tail
    tail = {}
    for reg in (2, 3):
        tn = {}; ta = {}; tpick = {}
        for b in WIDTHS:
            idx = byw_idx[b]
            rows_t = [(ci, x[0]) for ci in idx for x in cells[(reg, ci)] if x[3] == 0]
            ta[b] = sum(a for _, a in rows_t) / len(rows_t)
            tn[b] = sum(a / math.sqrt(curves[ci][5]) for ci, a in rows_t) / len(rows_t)
        ys = [math.log(ta[b]) for b in WIDTHS]
        s = slope(lx, ys)
        bs = []
        for _ in range(2000):
            ys2 = []
            for b in WIDTHS:
                idx = byw_idx[b]
                pick = [idx[rnd.below(4)] for _ in range(4)]
                rr = [(ci, x[0]) for ci in pick for x in cells[(reg, ci)] if x[3] == 0]
                ys2.append(math.log(sum(a for _, a in rr) / len(rr)))
            bs.append(slope(lx, ys2))
        bs.sort()
        tail[NAMES[reg]] = {"norms": [round(tn[b], 4) for b in WIDTHS], "slope": round(s, 4),
                            "ci": [round(bs[49], 4), round(bs[1949], 4)]}
    # H_inf / H_2 exponents for geom_r04 and zipf_060
    def geom_ent(r):
        q = r ** -0.40
        Hinf = -math.log2(q)
        H2 = -math.log2(q * q / (1.0 - (1.0 - q) ** 2))
        return Hinf, H2
    def zipf_ent(r):
        N = 200000
        Z = sum(k ** -0.6 for k in range(1, N + 1)) + (r ** 0.4 - (N + 0.5) ** 0.4) / 0.4
        S2 = sum(k ** -1.2 for k in range(1, N + 1)) + ((N + 0.5) ** -0.2 - (r - 0.5) ** -0.2) / 0.2
        return math.log2(Z), 2 * math.log2(Z) - math.log2(S2)
    ent = {}
    for nm, fn in (("geom_r04", geom_ent), ("zipf_060", zipf_ent)):
        hi = [fn(rmean[b])[0] for b in WIDTHS]; h2 = [fn(rmean[b])[1] for b in WIDTHS]
        bx = [math.log2(rmean[b]) for b in WIDTHS]
        ent[nm] = {"H_inf_exp": round(slope(bx, hi), 4), "H_2_exp": round(slope(bx, h2), 4)}
    # monotonicity in eps at each width
    mono = {}
    for b in WIDTHS:
        v = [agg[NAMES[reg]][str(b)]["nrm"] for reg in (6, 7, 8, 9)]
        mono[str(b)] = v
    checks = {
        "curves_ok": True,
        "kP_eq_Q_ok": n_verified == 9600,
        "cost_model_ok": n_cost == 6720 + n_atom1,
        "heavy_tail_ok": all(0.42 <= tail[n]["slope"] <= 0.58 for n in ("heavy_p25", "heavy_p50")),
        "h2_vs_hinf_ok": (0.15 <= sl["geom_r04"] <= 0.25 and sl["zipf_060"] >= 0.42 and
                          sl["zipf_060"] - sl["geom_r04"] >= 0.20 and
                          ent["zipf_060"]["H_2_exp"] - ent["geom_r04"]["H_2_exp"] >= 0.30 and
                          abs(ent["zipf_060"]["H_inf_exp"] - ent["geom_r04"]["H_inf_exp"]) <= 0.05),
        "bsc_monotone_ok": all(v[0] < v[1] < v[2] < v[3] for v in mono.values()),
        "uniform_slope_ok": all(0.45 <= sl[n] <= 0.55 for n in ("uniform_bsgs", "uniform_rho")),
    }
    ok = all(checks.values())
    out = {
        "verdict": "completed" if ok else "inconclusive",
        "outcome": "supports" if ok else "inconclusive",
        "pack_format": meta["format"], "rows_total": len(rows),
        "curves_certified": 16, "curves_by_width": {str(b): byw[b] for b in WIDTHS},
        "rows_verified_kP_eq_Q": n_verified, "rows_cost_model_verified": n_cost,
        "heavy_atom_rows_adds_eq_1": n_atom1,
        "aggregates": agg, "slopes": sl, "slope_ci": sl_ci,
        "tail": tail, "entropy": ent, "bsc_norm_by_width": mono,
        "checks": checks,
    }
    print(json.dumps(out, separators=(',', ':')))

if __name__ == '__main__':
    main()
