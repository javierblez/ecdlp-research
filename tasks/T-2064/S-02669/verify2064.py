#!/usr/bin/env python3
"""Self-contained verifier for T-2064. Standard library only.

Recomputes, from the shipped artifacts alone: curve certification, every target
scalar, the matched-psi deviations, D per cell, both pre-registered fits, the free
DB exponent, residuals, leave-one-DB-out alphas, curve-cluster CIs and the pairwise
alpha differences. Prints one JSON object on the last line.
"""
import base64, json, lzma, math, os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
def A(name): return os.path.join(HERE, name)

WS = (1, 4, 16, 64)
DB_BY_BITS = {24: (6, 8, 10), 32: (10, 12, 14), 36: (12, 14, 16)}
TARGET_PSI = (1/64.0, 1/16.0, 1/4.0)
MASK = (1 << 64) - 1

def sm64(x):
    x = (x + 0x9e3779b97f4a7c15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK
    return z ^ (z >> 31)

def is_prime(n, rounds=32):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if n % q == 0: return n == q
    d, s = n-1, 0
    while d % 2 == 0: d //= 2; s += 1
    rr = random.Random(n)
    for _ in range(rounds):
        a = rr.randrange(2, n-1); x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def ec_add(Pt, Qt, p, a):
    if Pt is None: return Qt
    if Qt is None: return Pt
    x1,y1 = Pt; x2,y2 = Qt
    if x1 == x2 and (y1+y2) % p == 0: return None
    l = (3*x1*x1 + a) * pow(2*y1, p-2, p) % p if Pt == Qt else (y2-y1) * pow(x2-x1, p-2, p) % p
    x3 = (l*l - x1 - x2) % p
    return (x3, (l*(x1-x3) - y1) % p)

def ec_mul(k, Pt, p, a):
    R, Qp = None, Pt
    while k:
        if k & 1: R = ec_add(R, Qp, p, a)
        Qp = ec_add(Qp, Qp, p, a); k >>= 1
    return R

def main():
    fail = []
    cur = json.load(open(A("curves2064.json")))
    cfg = {c["cell"]: c for c in json.load(open(A("configs2064.json")))}

    # ---- 1. certify curves ----
    ncert = 0; worst_dev = 0.0
    for bits_s, lst in cur.items():
        bits = int(bits_s)
        for e in lst:
            p, a, b, r, Pt = e["p"], e["a"], e["b"], e["r"], tuple(e["P"])
            okc = (is_prime(p) and is_prime(r)
                   and (4*p == e["t"]*e["t"] + 11*e["v"]*e["v"] or 4*p == e["t"]*e["t"] + 11*e["v"]*e["v"])
                   and (4*a*a*a + 27*b*b) % p != 0
                   and (Pt[1]*Pt[1] - Pt[0]**3 - a*Pt[0] - b) % p == 0
                   and ec_mul(r, Pt, p, a) is None
                   and pow(-32768 % p, 1, p) == ((-32768) % p))
            # j = -32768 check: a = 3c, b = 2c with c = j/(1728-j)
            j = (-32768) % p
            c0 = j * pow(1728 - j, p-2, p) % p
            isj = (a == 3*c0 % p and b == 2*c0 % p)
            if not isj:
                u = 2
                while pow(u, (p-1)//2, p) != p-1: u += 1
                for k in range(1, 6):
                    if a == 3*c0*pow(u, 2*k, p) % p and b == 2*c0*pow(u, 3*k, p) % p:
                        isj = True; break
            if not (okc and isj): fail.append("curve %d %d" % (bits, p))
            else: ncert += 1
            worst_dev = max(worst_dev, abs(0.5*math.log2(r) - bits/2.0))

    # ---- 2. matched psi per curve ----
    psi_worst = 0.0
    for bits, dbs in DB_BY_BITS.items():
        for db in dbs:
            for e in cur[str(bits)]:
                psi = (2.0**db)/math.sqrt(e["r"])
                t = min(TARGET_PSI, key=lambda q: abs(math.log2(psi/q)))
                psi_worst = max(psi_worst, abs(math.log2(psi/t)))
    if psi_worst > 0.25: fail.append("psi tolerance %.4f" % psi_worst)

    # ---- 3. decode rows ----
    txt = open(A("rows2064.lzma.b85")).read().split("\n")
    meta = json.loads(txt[0][len("#META "):])
    buf = lzma.decompress(base64.b85decode("".join(l.strip() for l in txt[1:] if l.strip())))
    pos = 0
    def rv():
        nonlocal pos
        v = 0; sh = 0
        while True:
            x = buf[pos]; pos += 1
            v |= (x & 0x7f) << sh
            if not (x & 0x80): return v
            sh += 7
    def unzz(u): return (u >> 1) if (u & 1) == 0 else -((u + 1) >> 1)

    SEED0 = meta["seed0"]
    agg = {}; n = nok = nsolved = 0; kbad = 0; scalar_checked = 0; scalar_bad = 0
    sample_every = 1
    for cell in sorted(cfg):
        c = cfg[cell]; w = c["w"]
        for ic in range(5):
            e = cur[str(c["bits"])][ic]
            r = e["r"]; p = e["p"]; a = e["a"]; Pt = tuple(e["P"])
            sd0 = (SEED0 + c["bits"]*7919 + c["db"]*1013 + w*131 + c["capmult"]*17
                   + ic*104729) & ((1 << 63) - 1)
            ideal = math.sqrt(math.pi * r / 2.0) / w
            for rep in range(80):
                kd = rv(); adds = rv(); rd = unzz(rv()); ent = rv()
                caprst = rv(); useless = rv(); degen = rv(); flags = buf[pos]; pos += 1
                okf = flags & 1; solved = (flags >> 1) & 1
                rounds = -(-adds // w) + rd
                sd = sm64(sd0 ^ (0x9e37 * (rep + 1) & MASK))
                kt = 1 + sm64(sd ^ 0xabcd1234) % (r - 1)
                kout = (kt + kd) % r
                if kd != 0: kbad += 1
                if okf and (rep % sample_every == 0):
                    Q1 = ec_mul(kout % r, Pt, p, a)
                    Q2 = ec_mul(kt, Pt, p, a)
                    scalar_checked += 1
                    if Q1 != Q2 or Q1 is None: scalar_bad += 1
                n += 1; nok += okf; nsolved += solved
                key = (c["bits"], c["db"], w, c["capmult"])
                g = agg.setdefault(key, {}).setdefault(ic, [0, 0.0, 0.0])
                g[0] += 1; g[1] += rounds; g[2] += ideal
    if pos != len(buf): fail.append("row stream length %d != %d" % (pos, len(buf)))
    if n != meta["rows"]: fail.append("row count")
    if kbad: fail.append("kdelta nonzero in %d rows" % kbad)
    if scalar_bad: fail.append("scalar mismatch in %d rows" % scalar_bad)
    if nsolved != n: fail.append("unsolved %d" % (n - nsolved))

    # ---- 4. fits ----
    def Dcell(key, sub):
        t = sr = si = 0.0
        for cc in sub:
            g = agg[key][cc]; t += g[0]; sr += g[1]; si += g[2]
        return sr/t - si/t
    def bfit(bits, dbs, w, cm, sub, to):
        xs = [float(1 << db) for db in dbs]; ys = [Dcell((bits, db, w, cm), sub) for db in dbs]
        k = len(xs)
        if to:
            b = sum(x*y for x,y in zip(xs,ys))/sum(x*x for x in xs); a0 = 0.0
        else:
            mx = sum(xs)/k; my = sum(ys)/k
            b = sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs); a0 = my-b*mx
        res = [y-(a0+b*x) for x,y in zip(xs,ys)]
        return a0, b, math.sqrt(sum(v*v for v in res)/k), max(abs(v)/abs(y) for v,y in zip(res,ys)), ys
    def alpha(bits, dbs, cm, sub, to):
        bs = []
        for w in WS:
            _, b, _, _, _ = bfit(bits, dbs, w, cm, sub, to)
            if b <= 0: return None, None
            bs.append(b)
        lx = [math.log(w) for w in WS]; ly = [math.log(x) for x in bs]
        mx = sum(lx)/4; my = sum(ly)/4
        return 1.0 + sum((x-mx)*(y-my) for x,y in zip(lx,ly))/sum((x-mx)**2 for x in lx), bs
    def ci(bits, dbs, cm, to, B=2000):
        rng = random.Random(20641219 + bits*101 + cm*7 + (1 if to else 0))
        cs = sorted(agg[(bits, dbs[0], WS[0], cm)].keys()); v = []
        for _ in range(B):
            x, _ = alpha(bits, dbs, cm, [rng.choice(cs) for _ in cs], to)
            if x is not None: v.append(x)
        v.sort()
        return [round(v[int(0.025*len(v))], 4), round(v[min(len(v)-1, int(0.975*len(v)))], 4)]

    out = {"ok": False, "task": "T-2064", "rows": n, "ok_rows": nok, "unsolved": n - nsolved,
           "curves_certified": ncert, "kdelta_nonzero": kbad,
           "scalar_checked": scalar_checked, "scalar_bad": scalar_bad,
           "worst_log2_sqrt_r_dev": round(worst_dev, 5),
           "worst_psi_log2_dev": round(psi_worst, 5),
           "cells": len(agg), "alpha": {}, "alpha_ci": {}, "b_of_w": {},
           "free_db_exponent": {}, "residual_maxrel": {}, "loo_alpha": {}, "pairwise": {}, "alpha_w16_64": {}}
    for cm in (4, 32):
        for bits in (24, 32, 36):
            dbs = DB_BY_BITS[bits]; sub = sorted(agg[(bits, dbs[0], 1, cm)].keys())
            for to, tag in ((True, "origin"), (False, "free")):
                a_, bs = alpha(bits, dbs, cm, sub, to)
                kk = "cm%d_%d_%s" % (cm, bits, tag)
                out["alpha"][kk] = None if a_ is None else round(a_, 4)
                if a_ is not None:
                    out["alpha_ci"][kk] = ci(bits, dbs, cm, to)
                    out["b_of_w"][kk] = [round(x, 4) for x in bs]
                mr = max(bfit(bits, dbs, w, cm, sub, to)[3] for w in WS)
                out["residual_maxrel"][kk] = round(mr, 4)
            qs = []
            for w in WS:
                ys = [Dcell((bits, db, w, cm), sub) for db in dbs]
                if min(ys) <= 0: qs.append(None); continue
                xs = [db*math.log(2.0) for db in dbs]; ly = [math.log(y) for y in ys]
                mx = sum(xs)/len(xs); my = sum(ly)/len(ly)
                qs.append(round(sum((x-mx)*(y-my) for x,y in zip(xs,ly))/sum((x-mx)**2 for x in xs), 4))
            out["free_db_exponent"]["cm%d_%d" % (cm, bits)] = qs
            loo = []
            for drop in dbs:
                sd2 = tuple(d for d in dbs if d != drop)
                x, _ = alpha(bits, sd2, cm, sub, True)
                loo.append(None if x is None else round(x, 4))
            out["loo_alpha"]["cm%d_%d" % (cm, bits)] = loo
        for to, tag in ((True, "origin"), (False, "free")):
            for b1, b2 in ((24,32),(24,36),(32,36)):
                rng = random.Random(777 + b1*31 + b2*37 + cm + (0 if to else 5)); v = []
                cs1 = sorted(agg[(b1, DB_BY_BITS[b1][0], 1, cm)].keys())
                cs2 = sorted(agg[(b2, DB_BY_BITS[b2][0], 1, cm)].keys())
                for _ in range(2000):
                    a1, _ = alpha(b1, DB_BY_BITS[b1], cm, [rng.choice(cs1) for _ in cs1], to)
                    a2, _ = alpha(b2, DB_BY_BITS[b2], cm, [rng.choice(cs2) for _ in cs2], to)
                    if a1 is not None and a2 is not None: v.append(a1-a2)
                if len(v) < 50:
                    out["pairwise"]["cm%d_%s_%d_%d" % (cm, tag, b1, b2)] = None; continue
                v.sort()
                lo = v[int(0.025*len(v))]; hi = v[min(len(v)-1, int(0.975*len(v)))]
                out["pairwise"]["cm%d_%s_%d_%d" % (cm, tag, b1, b2)] = [round(lo,4), round(hi,4),
                                                                        bool(lo <= 0 <= hi)]
        # exponent on the cap-insensitive walker subset
        for bits in (24, 32, 36):
            dbs = DB_BY_BITS[bits]; sub = sorted(agg[(bits, dbs[0], 1, cm)].keys())
            for to, tag in ((True, "origin"), (False, "free")):
                bs = []
                for w in (16, 64):
                    _, b, _, _, _ = bfit(bits, dbs, w, cm, sub, to)
                    bs.append(b)
                if min(bs) <= 0:
                    out["alpha_w16_64"]["cm%d_%d_%s" % (cm, bits, tag)] = None; continue
                sl = (math.log(bs[1]) - math.log(bs[0])) / (math.log(64) - math.log(16))
                out["alpha_w16_64"]["cm%d_%d_%s" % (cm, bits, tag)] = round(1.0 + sl, 4)
    out["ok"] = (len(fail) == 0)
    out["failures"] = fail
    print(json.dumps(out, sort_keys=True))
    return 0 if out["ok"] else 1

if __name__ == "__main__":
    sys.exit(main())
