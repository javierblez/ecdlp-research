#!/usr/bin/env python3
"""T-1937: absorption time of an escape-free folded walk on certified curves.

The walk steps from the canonical class representative and takes its jump index from a hash of
that representative, with no escape rule, so a cycle is absorbing.  The absorption step is
recorded directly, which has far more power than a success fraction: the survival law is read off
the whole distribution of first-cycle times.

A = 2 uses the negation map on curves with a != 0; the representative is the point whose y is at
most (p-1)/2.  A = 6 uses the order-6 fold on j = 0 curves; the representative is the orbit member
{+-P, +-phi(P), +-phi^2(P)} with the smallest x, ties broken by the smaller y.
"""
import json, math, os, sys
from concurrent.futures import ProcessPoolExecutor
M = (1 << 64) - 1
HERE = os.path.dirname(os.path.abspath(__file__))

def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & M
    z = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return z ^ (z >> 31)

class Rng:
    def __init__(self, s): self.s = s & M
    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & M
        return splitmix64(self.s)

def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q: l = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:      l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1: R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a); k >>= 1
    return R

def one_trial(job):
    A, c, J, seed, cap = job
    p, a, r = c['p'], c.get('a', 0), c['r']
    P = tuple(c['P'])
    half = (p - 1) // 2
    if A == 6:
        beta = c['beta']; beta2 = beta * beta % p
    rng = Rng(seed ^ 0x9E3779B97F4A7C15)
    jt = []
    for _ in range(J):
        jt.append(ec_mul(rng.next() % r, P, p, a))
    def fold(Pt):
        if Pt is None: return None
        x, y = Pt
        if A == 2:
            return (x, y) if y <= half else (x, p - y)
        cands = []
        for xx in (x, beta * x % p, beta2 * x % p):
            cands.append((xx, y)); cands.append((xx, p - y))
        return min(cands)
    st = Rng(seed * 2654435761 + 12345)
    W = ec_mul(1 + st.next() % (r - 1), P, p, a)
    cur = fold(W)
    # the walk is deterministic in the representative, so the first repeat of any state is the
    # entry into an absorbing cycle and the gap to the earlier visit is that cycle's period.
    # Recording the period, rather than only testing for period 2, is what makes the measurement
    # exact: a walk caught in a longer cycle would otherwise look like a survivor.
    seenp = {cur: 0}
    for step in range(1, cap + 1):
        i = splitmix64(cur[0]) % J
        nxt = ec_add(cur, jt[i], p, a)
        if nxt is None: return (step, 'identity')
        nxt = fold(nxt)
        prevstep = seenp.get(nxt)
        if prevstep is not None:
            return (step, 'p%d' % (step - prevstep))
        seenp[nxt] = step
        cur = nxt
    return (cap, 'censored')

def main():
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    NCURVE, NSTART = 20, 30
    cells = []
    for A, files in ((2, (('a2_curves40.json', 40), ('a2_curves44.json', 44))),
                     (6, (('a6_curves40.json', 40), ('a6_curves44.json', 44)))):
        for fn, bits in files:
            cs = json.load(open(os.path.join(HERE, fn)))[:NCURVE]
            for J in (64, 128, 256, 512):
                cells.append((A, bits, J, cs))
    out = open(os.path.join(HERE, 'walk.tsv'), 'a')
    have = set()
    if os.path.exists(os.path.join(HERE, 'walk.tsv')):
        for l in open(os.path.join(HERE, 'walk.tsv')):
            t = l.split('\t')
            if len(t) > 4: have.add(tuple(t[:4]))
    for (A, bits, J, cs) in cells:
        cap = 10 * A * J
        jobs = []
        for ci, c in enumerate(cs):
            for s in range(NSTART):
                key = (str(A), str(bits), str(J), str(ci * NSTART + s))
                if key in have: continue
                jobs.append((A, c, J, (A * 7919 + bits * 104729 + J * 1000003 + ci * 131 + s) & M, cap))
        if not jobs:
            print('cell A=%d bits=%d J=%d already done' % (A, bits, J), flush=True); continue
        res = []
        with ProcessPoolExecutor(max_workers=nproc) as ex:
            for k, rr in enumerate(ex.map(one_trial, jobs, chunksize=2)):
                res.append(rr)
        k = 0
        for ci in range(len(cs)):
            for s in range(NSTART):
                key = (str(A), str(bits), str(J), str(ci * NSTART + s))
                if key in have: continue
                step, kind = res[k]; k += 1
                out.write('%d\t%d\t%d\t%d\t%d\t%s\t%d\n' % (A, bits, J, ci * NSTART + s, step, kind, cap))
        out.flush()
        steps = [r_[0] for r_ in res if r_[1] != 'censored']
        print('A=%d bits=%d J=%d: n=%d mean=%.0f  pred A*J=%d  censored=%d'
              % (A, bits, J, len(res), sum(steps)/max(1,len(steps)), A*J,
                 sum(1 for r_ in res if r_[1] == 'censored')), flush=True)
if __name__ == '__main__': main()
