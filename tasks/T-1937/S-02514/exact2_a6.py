#!/usr/bin/env python3
"""T-1937, criterion 1: exact absorbing-cycle probability from the fold algebra.

Model.  Work in the exponent group Z_r, where the fold is multiplication by a unit: {1,-1} for
the negation map (A = 2) and {1,-1,lam,-lam,lam^2,-lam^2} with lam^2+lam+1 = 0 mod r for the
order-6 G6 fold (A = 6).  The canonical representative of a class is the smallest member of its
orbit.  In the real walk the jump index is a pseudorandom function of the representative, through
a hash of its x-coordinate, so it is modelled here as splitmix64(representative) mod J rather
than as representative mod J: the latter would impose an arithmetic congruence that the real
walk does not have, and it produces structured clusters of cycles that are an artifact of the
model.

With the index fixed, every class is enumerated and the cycles are counted exactly: a 1-cycle is
rep(X + c_idx(X)) = X and a 2-cycle is rep(Y + c_idx(Y)) = X with Y = rep(X + c_idx(X)) != X.
Both are absorbing when there is no escape.  Pooling over many jump tables gives a rate with a
Poisson interval and no sampling of walks at all.
"""
import json, math, sys
M = (1 << 64) - 1

def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & M
    z = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return z ^ (z >> 31)

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def find_lam(r):
    for g in range(2, 500):
        l = pow(g, (r - 1)//3, r)
        if l != 1 and (l*l + l + 1) % r == 0: return l
    return None

def enumerate_cycles(A, r, J, seed, lam=None):
    if A == 2: us = (1, r-1)
    else:
        l2 = lam*lam % r
        us = (1, r-1, lam, (r-lam) % r, l2, (r-l2) % r)
    c = [splitmix64(seed * 1000003 + i * 7919) % r for i in range(J)]
    # canonical representative of every nonzero class, computed once
    repof = [0]*r
    reps = []
    for X in range(1, r):
        if repof[X]: continue
        orb = {u*X % r for u in us}
        mn = min(orb)
        for v in orb: repof[v] = mn
        reps.append(mn)
    one = two = 0
    for X in reps:
        Y = repof[(X + c[splitmix64(X) % J]) % r]
        if Y == 0: continue
        if Y == X: one += 1; continue
        Z = repof[(Y + c[splitmix64(Y) % J]) % r]
        if Z == X: two += 1
    return len(reps), one, two

def pois_ci(k, exposure):
    """95% interval for a rate from a Poisson count, Garwood bounds via the chi-square quantile"""
    if k == 0: return (0.0, 3.6889 / exposure)
    lo = 0.5 * _chi2inv(0.025, 2*k) / exposure
    hi = 0.5 * _chi2inv(0.975, 2*k + 2) / exposure
    return (lo, hi)

def _chi2inv(p, df):
    """quantile of chi-square by bisection on the regularized lower incomplete gamma"""
    def gammainc(s, x):
        if x < s + 1:
            t = 1.0/s; tot = t; n = 0
            while n < 10000:
                n += 1; t *= x/(s+n); tot += t
                if abs(t) < abs(tot)*1e-15: break
            return tot * math.exp(-x + s*math.log(x) - math.lgamma(s))
        f = 1e-300; C = f; D = 0.0
        for i in range(1, 10000):
            an = -(i-1)*(i-1-s) if i > 1 else 1.0
            b = x + 1 - s + 2*(i-1) if i > 1 else x + 1 - s
            D = b + an*D
            if abs(D) < 1e-300: D = 1e-300
            C = b + an/C
            if abs(C) < 1e-300: C = 1e-300
            D = 1.0/D; dl = C*D; f *= dl
            if abs(dl - 1) < 1e-15: break
        return 1 - math.exp(-x + s*math.log(x) - math.lgamma(s)) * f
    lo, hi = 0.0, max(df*10.0, 100.0)
    for _ in range(200):
        mid = (lo + hi)/2
        if gammainc(df/2.0, mid/2.0) < p: lo = mid
        else: hi = mid
    return (lo + hi)/2

if __name__ == '__main__':
    NS = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    RS2 = []  # the A=2 sweep is already complete in exact_out_a2.json
    RS6 = [40009, 80071, 160009]  # primes congruent to 1 mod 3, so the order-6 fold exists
    rows = []
    for A, RS in ((2, RS2), (6, RS6)):
        for r in RS:
            if not is_prime(r): print('skip composite', r); continue
            lam = find_lam(r) if A == 6 else None
            if A == 6 and lam is None: print('no lam', r); continue
            for J in (64, 128, 256, 512):
                tot_cls = tot_one = tot_two = 0
                for seed in range(1, NS+1):
                    n, o, t = enumerate_cycles(A, r, J, seed, lam)
                    tot_cls += n; tot_one += o; tot_two += t
                rate2 = tot_two / tot_cls
                lo, hi = pois_ci(tot_two, tot_cls)
                rec = dict(A=A, r=r, J=J, tables=NS, classes=tot_cls, one=tot_one, two=tot_two,
                           rate_two=rate2, ci=[lo, hi], pred=1.0/(A*J),
                           ratio=rate2*A*J if rate2 else 0.0)
                rows.append(rec)
                print('A=%d r=%-7d J=%-4d tables=%d  two=%-5d rate=%.3e  CI [%.3e, %.3e]  1/(AJ)=%.3e  rate/pred=%.3f'
                      % (A, r, J, NS, tot_two, rate2, lo, hi, 1.0/(A*J), rec['ratio']), flush=True)
    json.dump(rows, open('exact_out_a6.json','w'))
