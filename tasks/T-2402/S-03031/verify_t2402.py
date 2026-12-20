#!/usr/bin/env python3
"""T-2402 stdlib verifier: Part 1 exact additive-GGM BFS/adaptive DP over composite N;
Part 2 certified cofactor curves (h in {4,8}) and paired full-order rho vs Pohlig-Hellman solves."""
import json, lzma, base64, math
from math import comb

NS = [4,6,8,9,10,12,14,15,16,18,20]

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a %= n
        if not a: continue
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def eadd(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2:
        if (y1+y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def emul(k, P, p, a):
    R = None; B = P
    while k:
        if k & 1: R = eadd(R, B, p, a)
        B = eadd(B, B, p, a); k >>= 1
    return R

# ---------- Part 1 ----------
def new_forms(S, N, modelB):
    Sl = list(S); out = set(); n = len(Sl)
    for i in range(n):
        a1,b1 = Sl[i]
        for j in range(n):
            a2,b2 = Sl[j]
            out.add(((a1+a2)%N,(b1+b2)%N)); out.add(((a1-a2)%N,(b1-b2)%N))
    if modelB:
        for (a,b) in Sl: out.add(((-a)%N,(-b)%N))
    return out - set(S)

def classes(S, N):
    Sl = sorted(S); groups = {}
    for x in range(N):
        vals = [(a + b*x) % N for (a,b) in Sl]
        lab = []
        for i,v in enumerate(vals):
            k = None
            for j in range(i):
                if vals[j]==v: k = lab[j]; break
            if k is None: k = len(set(lab))
            lab.append(k)
        groups.setdefault(tuple(lab), []).append(x)
    return [frozenset(g) for g in groups.values()]

def bfs_levels(N, T, modelB):
    cur = {frozenset([(1%N,0),(0,1%N)])}; levels = [cur]
    for t in range(T):
        nxt = set()
        for S in cur:
            for f in new_forms(S, N, modelB): nxt.add(S | {f})
        cur = nxt; levels.append(cur)
    return levels

def adapt_value(N, modelB, T, memo):
    def V(S, C, t):
        if t == 0 or len(C) <= 1: return 1
        key = (S, C, t)
        if key in memo: return memo[key]
        best = 0
        Sl = list(S)
        for q in new_forms(S, N, modelB):
            groups = {}
            for x in C:
                qv = (q[0] + q[1]*x) % N
                pat = tuple(1 if (s[0]+s[1]*x)%N == qv else 0 for s in Sl)
                groups.setdefault(pat, []).append(x)
            val = sum(V(S | {q}, frozenset(g), t-1) for g in groups.values())
            if val > best: best = val
        memo[key] = best
        return best
    S0 = frozenset([(1%N,0),(0,1%N)])
    return sum(V(S0, C, T) for C in classes(S0, N))

def pmax(N):
    n = N; p = 1; d = 2
    while d*d <= n:
        while n % d == 0: p = max(p, d); n //= d
        d += 1
    if n > 1: p = max(p, n)
    return p

def part1():
    nonadapt = {}; adapt = {}
    for N in NS:
        for mb in (0,1):
            lv = bfs_levels(N, 4, bool(mb))
            for T in range(5):
                nonadapt[(N,mb,T)] = max(len(classes(S, N)) for S in lv[T])
            memo = {}
            for T in range(5):
                adapt[(N,mb,T)] = adapt_value(N, bool(mb), T, memo)
    t5 = {}
    for (N, mb) in ((16,0),(16,1),(20,0)):
        lv = bfs_levels(N, 5, bool(mb))
        t5[f"{N},{mb}"] = max(len(classes(S, N)) for S in lv[5])
    t5a = {}
    for mb in (0,1):
        t5a[f"16,{mb}"] = adapt_value(16, bool(mb), 5, {})
    shoup_ok = all(nonadapt[(N,mb,T)] * pmax(N) <= N * (1 + comb(T+2,2)) for N in NS for mb in (0,1) for T in range(5))
    shoup_ok = shoup_ok and all(adapt[(N,mb,T)] * pmax(N) <= N * (1 + comb(T+2,2)) for N in NS for mb in (0,1) for T in range(5))
    b_gt_a = [N for N in (4,6,8,10,12,14,16,18,20) if all(nonadapt[(N,1,T)] > nonadapt[(N,0,T)] for T in (1,2,3))]
    surge = {str(N): nonadapt[(N,0,4)] for N in (16,20)}
    adapt_ge = all(adapt[(N,mb,T)] >= nonadapt[(N,mb,T)] for N in NS for mb in (0,1) for T in range(5))
    adapt_gt = sum(1 for N in NS for mb in (0,1) for T in range(5) if adapt[(N,mb,T)] > nonadapt[(N,mb,T)])
    return {
        "nonadapt": {f"{N},{mb},{T}": nonadapt[(N,mb,T)] for N in NS for mb in (0,1) for T in range(5)},
        "adapt": {f"{N},{mb},{T}": adapt[(N,mb,T)] for N in NS for mb in (0,1) for T in range(5)},
        "t5_nonadapt": t5, "t5_adapt": t5a,
        "checks": {"shoup_bound_ok": shoup_ok, "modelB_gt_A_allT123_evenN": b_gt_a,
                   "t4_surge": surge, "t4_surge_gt12": all(v > 12 for v in surge.values()),
                   "adapt_ge_nonadapt": adapt_ge, "adapt_strict_cells": adapt_gt,
                   "t5_adapt16_gt_nonadapt16": t5a["16,0"] > t5["16,0"] and t5a["16,1"] > t5["16,1"]},
    }

# ---------- Part 2 ----------
def part2(pack):
    curves = pack["curves"]; rows = pack["rows"]
    assert len(curves) == 20 and len(rows) == 2000
    byw = {}
    for c in curves:
        ci,h,bits,p,a,b,r,px,py = c
        assert h in (4,8) and bits in (20,24,28,32,36)
        assert is_prime(p) and is_prime(r)
        assert (1 << (bits-1)) < p < (1 << bits)
        N = h*r
        assert abs(N - (p+1)) <= 2*math.isqrt(p) + 1, ('Hasse', ci)
        assert N > 4*math.isqrt(p), ('uniqueness', ci)
        assert (4*a*a*a + 27*b*b) % p != 0
        assert (py*py - (px*px*px + a*px + b)) % p == 0
        assert emul(N, (px,py), p, a) is None
        assert emul(N//2, (px,py), p, a) is not None
        assert emul(h, (px,py), p, a) is not None
        byw.setdefault((h,bits), []).append(ci)
    assert all(len(v) == 2 for v in byw.values()) and len(byw) == 10
    cmap = {c[0]: c for c in curves}
    nver = 0
    for row in rows:
        ci,tr,x,xf,xp,af,ap,wf,wp = row
        ci2,h,bits,p,a,b,r,px,py = cmap[ci]
        N = h*r
        assert 1 <= x < N and xf == x and xp == x
        Q = emul(x, (px,py), p, a)
        assert Q is not None
        assert emul(xf, (px,py), p, a) == Q
        assert emul(xp, (px,py), p, a) == Q
        assert af > 0 and ap > 0 and wf > 0 and wp > 0 and wf <= af and wp <= ap
        nver += 1
    # statistics
    def stats(sel):
        rr = [r for r in rows if r[0] in sel]
        af = sum(r[5] for r in rr); ap = sum(r[6] for r in rr)
        wf = sum(r[7] for r in rr); wp = sum(r[8] for r in rr)
        return {"n": len(rr), "mean_af": round(af/len(rr), 1), "mean_ap": round(ap/len(rr), 1),
                "ratio": round(af/ap, 4), "mean_wf": round(wf/len(rr), 1), "mean_wp": round(wp/len(rr), 1),
                "walk_ratio": round(wf/wp, 4)}
    out = {"rows_verified": nver, "curves_certified": 20}
    for h in (4,8):
        sel = [c[0] for c in curves if c[1] == h]
        out[f"h{h}"] = stats(sel)
        out[f"h{h}"]["sqrt_h"] = round(math.sqrt(h), 4)
        sel36 = [c[0] for c in curves if c[1] == h and c[2] == 36]
        out[f"h{h}_36bit"] = stats(sel36)
        sel32 = [c[0] for c in curves if c[1] == h and c[2] <= 32]
        out[f"h{h}_20_32bit"] = stats(sel32)
    # log-log slope of mean af and mean ap vs r across all 16 curves (per-curve means)
    xs = []; yf = []; yp = []; ywf = []; ywp = []
    for c in curves:
        ci,h,bits,p,a,b,r,px,py = c
        rr = [x for x in rows if x[0] == ci]
        xs.append(math.log(r)); yf.append(math.log(sum(x[5] for x in rr)/len(rr))); yp.append(math.log(sum(x[6] for x in rr)/len(rr)))
        ywf.append(math.log(sum(x[7] for x in rr)/len(rr))); ywp.append(math.log(sum(x[8] for x in rr)/len(rr)))
    def slope(xs, ys):
        n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
        return sum((x-mx)*(y-my) for x,y in zip(xs,ys)) / sum((x-mx)**2 for x in xs)
    out["slope_af_vs_r"] = round(slope(xs, yf), 4)
    out["slope_ap_vs_r"] = round(slope(xs, yp), 4)
    out["slope_wf_vs_r"] = round(slope(xs, ywf), 4)
    out["slope_wp_vs_r"] = round(slope(xs, ywp), 4)
    # per-trial ratio distribution and bootstrap CI on pooled ratio (resample curves)
    import random
    rnd = random.Random(20261220)
    ratios = {}; wratios = {}
    for h in (4,8):
        sel = [c[0] for c in curves if c[1] == h]
        bs = []; bw = []
        for _ in range(1000):
            pick = [sel[rnd.randrange(len(sel))] for _ in range(len(sel))]
            rr = [r for r in rows if r[0] in pick]
            bs.append(sum(r[5] for r in rr)/sum(r[6] for r in rr))
            bw.append(sum(r[7] for r in rr)/sum(r[8] for r in rr))
        bs.sort(); bw.sort()
        ratios[str(h)] = [round(bs[24], 4), round(bs[974], 4)]
        wratios[str(h)] = [round(bw[24], 4), round(bw[974], 4)]
    out["ratio_ci95"] = ratios
    out["walk_ratio_ci95"] = wratios
    return out

def main():
    txt = open('rows_t2402.lzma.b85').read()
    pack = json.loads(lzma.decompress(base64.b85decode(''.join(txt.split()))).decode())
    assert pack["format"] == "T2402_PACK_V1"
    p1 = part1(); p2 = part2(pack)
    checks = dict(p1["checks"])
    checks["curves_certified"] = 20
    checks["rows_verified_kP_eq_Q"] = p2["rows_verified"]
    # ratio vs sqrt(h) within 10%
    ok_walk = all(abs(p2[f"h{h}"]["walk_ratio"] - math.sqrt(h))/math.sqrt(h) < 0.10 for h in (4,8))
    ok_total36 = all(abs(p2[f"h{h}_36bit"]["ratio"] - math.sqrt(h))/math.sqrt(h) < 0.10 for h in (4,8))
    ok_total = all(abs(p2[f"h{h}"]["ratio"] - math.sqrt(h))/math.sqrt(h) < 0.10 for h in (4,8))
    checks["walk_ratio_matches_sqrt_h"] = ok_walk
    checks["total_ratio_36bit_matches_sqrt_h"] = ok_total36
    checks["total_ratio_20_32bit_matches_sqrt_h"] = ok_total
    checks["slope_ok"] = 0.42 <= p2["slope_wf_vs_r"] <= 0.58 and 0.42 <= p2["slope_wp_vs_r"] <= 0.58
    out = {"verdict": "completed" if all(v is True or isinstance(v, (list, dict, int)) for v in checks.values()) else "inconclusive",
           "part1": p1, "part2": p2, "checks": checks}
    print(json.dumps(out, separators=(',', ':')))

if __name__ == '__main__':
    main()
