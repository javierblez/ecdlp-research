#!/usr/bin/env python3
"""T-3678 (branch R278, third subtask): auxiliary curves with 12 | #E.

Question: does combining full rational 2-torsion with a rational 3-torsion point raise the
B-smooth-order probability of auxiliary curves E/F_r to the sieved density of multiples of 12?
Self-contained pure-stdlib verifier:
  1. 40 certified primes r (20 at 24 bits, 20 at 28 bits) from a fixed seed.
  2. Per prime: sample distinct e1, e2, e3 in F_r with e1 + e2 + e3 = 0, set
     a = e1e2 + e1e3 + e2e3, b = -e1e2e3, so X^3 + aX + b splits (full 2-torsion, 4 | #E);
     compute the exact order by BSGS and keep the curve iff 3 | #E, until 200 curves.
  3. Every kept order carries a strong certificate: [N]P = [N]P' = O for two independent random
     points and lcm(ord P, ord P') above the Hasse-interval length, so N is the unique
     multiple of that lcm inside the interval.
  4. k12(u) = number of B-smooth orders, B = floor(r^(1/u)), from an exact sieve, cross-checked
     on every order by trial division + primorial gcd; prediction P12(u) = mean over primes of
     the sieved B-smooth density on [ceil((r+1-s)/12), floor((r+1+s)/12)], s = floor(2 sqrt r).
No sub-sqrt(r) ECDLP claim (no_sub_sqrt_claim = true).
"""
import json
import math
import random
import sys
import time
from bisect import bisect_right
from math import gcd, isqrt, log

SEED = 20261221
TASK = "T-3678"
DIV = 12
US = (2.0, 2.5, 3.0)
N_PER_SIZE = 20
N_CURVES = 200
BATCH = 200
RANDOM_K = {"2.0": 2589, "2.5": 1167, "3.0": 473}     # verified random baseline, S-04309
G_MIN = 1.30
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
SMALL_LIMIT = 1000
GRID_W = 4096
LN2 = log(2.0)
COF_L = (2, 3, 5, 7, 11, 13)


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def gen_primes(rng, bits, count):
    out, seen = [], set()
    while len(out) < count:
        n = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if n in seen or not is_prime(n):
            continue
        seen.add(n)
        out.append(n)
    return out


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(sieve[i * i:: i]))
    return [i for i in range(2, n + 1) if sieve[i]]


def iroot(n, k):
    x = int(round(n ** (1.0 / k)))
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def smoothness_bound(r, u):
    # B = floor(r^(1/u)) in exact integer arithmetic
    if u == 2.0:
        return iroot(r, 2)
    if u == 2.5:
        return iroot(r * r, 5)
    if u == 3.0:
        return iroot(r, 3)
    raise ValueError(u)


def is_smooth_indep(n, B, primes_small, prim2):
    # independent of the interval sieve: trial division by primes <= SMALL_LIMIT, then a
    # single gcd with the SQUARE (prim2) of the primorial of the primes in (SMALL_LIMIT, B]
    # (the square is needed for prime squares p^2 with p > SMALL_LIMIT; p^3 > 2^28 is impossible)
    for q in primes_small:
        if q > B:
            break
        while n % q == 0:
            n //= q
    if n == 1 or n <= B:
        return True
    return gcd(n, prim2) == n


def sqrt_mod(v, p):
    if v == 0:
        return 0
    if p % 4 == 3:
        return pow(v, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t, res = pow(v, q, p), pow(v, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c = i, b * b % p
        t, res = t * c % p, res * b % p
    return res


def rand_point(r, a, b, rng, bits):
    while True:
        x = rng.getrandbits(bits) % r
        v = (x * x % r * x + a * x + b) % r
        if pow(v, (r - 1) // 2, r) == 1:
            return x, sqrt_mod(v, r)


def binv(ds, p):
    # Montgomery batch inversion
    pref = [1] * (len(ds) + 1)
    acc = 1
    for i, d in enumerate(ds):
        acc = acc * d % p
        pref[i + 1] = acc
    inv = pow(acc, p - 2, p)
    out = [0] * len(ds)
    for i in range(len(ds) - 1, -1, -1):
        out[i] = pref[i] * inv % p
        inv = inv * ds[i] % p
    return out


def _add_one(a, x1, y1, x2, y2, p):
    if x1 is None:
        return x2, y2
    if x2 is None:
        return x1, y1
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def _slow(A, X1, Y1, X2, Y2, p):
    pairs = [_add_one(A[i], X1[i], Y1[i], X2[i], Y2[i], p) for i in range(len(X1))]
    return [q[0] for q in pairs], [q[1] for q in pairs]


def badd(A, X1, Y1, X2, Y2, p):
    if None in X1 or None in X2:
        return _slow(A, X1, Y1, X2, Y2, p)
    D = [(x2 - x1) % p for x1, x2 in zip(X1, X2)]
    if 0 in D:
        return _slow(A, X1, Y1, X2, Y2, p)
    Nm = [(y2 - y1) % p for y1, y2 in zip(Y1, Y2)]
    L = [a * b % p for a, b in zip(Nm, binv(D, p))]
    X3 = [(l * l - x1 - x2) % p for l, x1, x2 in zip(L, X1, X2)]
    Y3 = [(l * (x1 - x3) - y1) % p for l, x1, x3, y1 in zip(L, X1, X3, Y1)]
    return X3, Y3


def bdbl(A, X, Y, p):
    if None in X or 0 in Y:
        return _slow(A, X, Y, X, Y, p)
    Nm = [(3 * x * x + a) % p for x, a in zip(X, A)]
    L = [a * b % p for a, b in zip(Nm, binv([2 * y % p for y in Y], p))]
    X3 = [(l * l - 2 * x) % p for l, x in zip(L, X)]
    Y3 = [(l * (x - x3) - y) % p for l, x, x3, y in zip(L, X, X3, Y)]
    return X3, Y3


def bmul(k, A, X, Y, p):
    RX, RY = X[:], Y[:]
    for bit in bin(k)[3:]:
        RX, RY = bdbl(A, RX, RY, p)
        if bit == "1":
            RX, RY = badd(A, RX, RY, X, Y, p)
    return RX, RY


def bmul_multi(A, X, Y, K, p):
    # one scalar per point
    n = len(X)
    RX, RY = [None] * n, [None] * n
    for s in range(max(K).bit_length() - 1, -1, -1):
        RX, RY = bdbl(A, RX, RY, p)
        idx = [i for i in range(n) if (K[i] >> s) & 1]
        if idx:
            SX, SY = badd([A[i] for i in idx], [RX[i] for i in idx], [RY[i] for i in idx],
                          [X[i] for i in idx], [Y[i] for i in idx], p)
            for j, i in enumerate(idx):
                RX[i], RY[i] = SX[j], SY[j]
    return RX, RY


# ----------------------------------------------------------------------------- BSGS
def bsgs_trace(r, A, P):
    # Frobenius trace t, |t| <= sqrt(4r), with [t]P = [r+1]P for every point P
    n = len(A)
    X, Y = [q[0] for q in P], [q[1] for q in P]
    RX, RY = bmul(r + 1, A, X, Y, r)
    S = isqrt(4 * r)
    m = isqrt(S) + 1
    imax = S // m + 2
    tab = [dict() for _ in range(n)]
    for i in range(n):
        tab[i][X[i]] = (1, Y[i])
    cx, cy = X, Y
    for j in range(2, m + 1):
        cx, cy = badd(A, cx, cy, X, Y, r)
        i = 0
        for x, y in zip(cx, cy):
            tab[i][x] = (j, y)
            i += 1
    MX, MY = bmul(m, A, X, Y, r)
    aA, aRX, aRY, aMX, aMY = A[:], RX[:], RY[:], MX[:], MY[:]
    gx, gy, act = MX[:], MY[:], list(range(n))
    res = [None] * n
    for i in range(1, imax + 1):
        # R - [i*m]P and R + [i*m]P cover traces t = +-i*m +- j
        QX, QY = badd(aA, aRX, aRY, gx, [None if g is None else (-g) % r for g in gy], r)
        Q2X, Q2Y = badd(aA, aRX, aRY, gx, gy, r)
        keep = []
        for k in range(len(act)):
            hit = None
            if QX[k] is None:
                hit = i * m
            else:
                e = tab[act[k]].get(QX[k])
                if e is not None:
                    j, yj = e
                    hit = i * m + j if QY[k] == yj else i * m - j
            if hit is None:
                if Q2X[k] is None:
                    hit = -i * m
                else:
                    e = tab[act[k]].get(Q2X[k])
                    if e is not None:
                        j, yj = e
                        hit = -i * m + j if Q2Y[k] == yj else -i * m - j
            if hit is None:
                keep.append(k)
            else:
                res[act[k]] = hit
        if not keep:
            break
        if len(keep) < len(act):
            act = [act[k] for k in keep]
            aA = [aA[k] for k in keep]
            aRX, aRY = [aRX[k] for k in keep], [aRY[k] for k in keep]
            aMX, aMY = [aMX[k] for k in keep], [aMY[k] for k in keep]
            gx, gy = [gx[k] for k in keep], [gy[k] for k in keep]
        gx, gy = badd(aA, gx, gy, aMX, aMY, r)
    return res


def curve_orders(r, A, B, rng, bits):
    n = len(A)
    todo = list(range(n))
    N = [None] * n
    for _attempt in range(6):
        P = [rand_point(r, A[i], B[i], rng, bits) for i in todo]
        t = bsgs_trace(r, [A[i] for i in todo], P)
        cand = [r + 1 - ti for ti in t]
        P2 = [rand_point(r, A[i], B[i], rng, bits) for i in todo]
        X2, Y2 = [q[0] for q in P2], [q[1] for q in P2]
        Z = bmul_multi([A[i] for i in todo], X2, Y2, cand, r)[0]
        left = []
        for k, i in enumerate(todo):
            # certificate: N in the Hasse interval and [N]P' = O for a second random point P'
            if cand[k] > 0 and (r + 1 - cand[k]) ** 2 <= 4 * r and Z[k] is None:
                N[i] = cand[k]
            else:
                left.append(i)
        todo = left
        if not todo:
            return N
    raise RuntimeError("two-point certificate failed")


def sieve_window(lo, L, B, primes):
    # rem[i] = lo + i with every prime-power factor <= B removed; 1 <=> B-smooth
    rem = list(range(lo, lo + L))
    hi = lo + L
    k = bisect_right(primes, min(B, L // 2 - 1))
    for q in primes[:k]:
        start = (q - lo % q) % q
        rem[start::q] = [v // q for v in rem[start::q]]
        pe = q * q
        while pe < hi:
            s = (pe - lo % pe) % pe
            if s < L:
                rem[s::pe] = [v // q for v in rem[s::pe]]
            pe *= q
    # larger primes: at most two multiples of each power inside the window
    for q in primes[k:bisect_right(primes, B)]:
        pe = q
        while pe < hi:
            for s in range((pe - lo % pe) % pe, L, pe):
                rem[s] //= q
            pe *= q
    return rem


class DensityGrid:
    # Sieved densities of a uniform integer near x on the grid x = r/2^j (adaptive window,
    # at least 4B), a final point just above B and the anchor (B, 1); quadratic Lagrange
    # interpolation in log x. Series:
    #   S  : B-smooth density;
    #   W  : B-smooth density with torsion tail weights prod_{ell | n} ell/(ell-1);
    #   W0 : total density with the same weights (normalisation of W).
    # Tail weights apply to primes ell with L_TAIL < ell <= B and r not= 1 (mod ell).
    def __init__(self, r, B, primes, tail=(13, 13)):
        self.B = B
        self.lB = log(B)
        self.xs, self.S, self.W, self.W0, self.nw = [], [], [], [], []
        self.tail = [ell for ell in primes if tail[0] < ell <= B and r % ell != 1]
        x = r
        while x >= 4 * B:
            self._add(x, primes)
            x //= 2
        if x >= 2 * B:
            self._add(x, primes)
        self.n_reg = len(self.xs)
        self._add(B + B // 4, primes)
        self.xs.append(B)
        self.S.append(1.0)
        self.W.append(None)
        self.W0.append(None)
        self.nw.append(1)
        self.n = len(self.xs)
        self.lx = [log(v) for v in self.xs]
        self.lx_last = self.lx[self.n - 2]
        self.lx0 = self.lx[0]
        self.var = [s * (1 - s) / w for s, w in zip(self.S, self.nw)]

    def _add(self, x, primes):
        w = max(64, min(GRID_W, x // 16))
        lo = x - w // 2
        L = w
        rem = list(range(lo, lo + L))
        hi = lo + L
        k = bisect_right(primes, min(self.B, L // 2 - 1))
        wt = [1.0] * L
        kt = bisect_right(self.tail, L - 1)
        for ell in self.tail[:kt]:
            f = ell / (ell - 1.0)
            s = (ell - lo % ell) % ell
            if s < L:
                wt[s::ell] = [v * f for v in wt[s::ell]]
        for ell in self.tail[kt:]:
            s = (ell - lo % ell) % ell
            if s < L:
                wt[s] *= ell / (ell - 1.0)
        for q in primes[:k]:
            start = (q - lo % q) % q
            rem[start::q] = [v // q for v in rem[start::q]]
            pe = q * q
            while pe < hi:
                s = (pe - lo % pe) % pe
                if s < L:
                    rem[s::pe] = [v // q for v in rem[s::pe]]
                pe *= q
        for q in primes[k:bisect_right(primes, self.B)]:
            pe = q
            while pe < hi:
                for s in range((pe - lo % pe) % pe, L, pe):
                    rem[s] //= q
                pe *= q
        self.xs.append(x)
        self.S.append(rem.count(1) / w)
        self.W.append(sum(wt[i] for i, v in enumerate(rem) if v == 1) / w)
        self.W0.append(sum(wt) / w)
        self.nw.append(w)

    def _generic(self, ly):
        # quadratic Lagrange weights (index, weight) at the 3 grid points nearest to log(y) = ly
        j = 0
        while j + 1 < self.n and self.lx[j + 1] >= ly:
            j += 1
        lo = max(0, min(j - 1, self.n - 3))
        out = []
        for i in (lo, lo + 1, lo + 2):
            w = 1.0
            for m in (lo, lo + 1, lo + 2):
                if m != i:
                    w *= (ly - self.lx[m]) / (self.lx[i] - self.lx[m])
            out.append((i, w))
        return out

    def fast_weights(self, ly):
        # uniform part of the grid: lx_j = lx0 - j*ln2, so the weights depend only on the
        # fractional position t (points j-1, j, j+1); generic formula elsewhere
        pos = (self.lx0 - ly) / LN2
        j = int(pos)
        if 1 <= j and j + 1 <= self.n_reg - 1:
            t = pos - j
            return j - 1, t * (t - 1.0) * 0.5, 1.0 - t * t, t * (t + 1.0) * 0.5
        gen = self._generic(ly)
        return gen[0][0], gen[0][1], gen[1][1], gen[2][1]

    def value(self, ly):
        if ly <= self.lB:
            return 1.0
        i, w0, w1, w2 = self.fast_weights(ly)
        return max(0.0, min(1.0, w0 * self.S[i] + w1 * self.S[i + 1] + w2 * self.S[i + 2]))


def divisors_mu(prime_list):
    out = [(1, 1, 0.0)]
    for ell in prime_list:
        out = out + [(d * ell, -mu, ld + log(ell)) for d, mu, ld in out]
    return out


def cofactor_probs(N, lr, Lp, grid, ext=False):
    # P(N B-smooth | exact L-smooth part g of N) under the model
    # "cofactor is a random L-rough integer near r/g":
    #   R(x) = sum_{d | P(L)} mu(d) S_B(x/d) / d / phi(L),   phi(L) = prod (1 - 1/ell)
    # With ext=True, S_B is replaced by the ratio W/W0 of tail-weighted densities.
    Phi = 1.0
    for ell in Lp:
        Phi *= 1.0 - 1.0 / ell
    dm = divisors_mu(Lp)
    S = grid.S
    W, W0 = grid.W, grid.W0
    last = grid.n - 2
    probs, coef = [], [0.0] * grid.n
    for Ni in N:
        lg = 0.0
        m = Ni
        for ell in Lp:
            if m % ell == 0:
                le = log(ell)
                while m % ell == 0:
                    m //= ell
                    lg += le
        lx = lr - lg                      # log(r/g)
        if lx <= grid.lB:
            probs.append(1.0)
            continue
        val = val0 = 0.0
        for d, mu, ld in dm:
            c = mu / d
            ly = lx - ld
            if ly <= grid.lB:
                if ext:
                    val += c * W[last]
                    val0 += c * W0[last]
                else:
                    val += c
                continue
            i, w0, w1, w2 = grid.fast_weights(ly)
            if ext:
                if ly <= grid.lx_last:
                    val += c * W[last]
                    val0 += c * W0[last]
                else:
                    val += c * (w0 * W[i] + w1 * W[i + 1] + w2 * W[i + 2])
                    val0 += c * (w0 * W0[i] + w1 * W0[i + 1] + w2 * W0[i + 2])
                continue
            val += c * (w0 * S[i] + w1 * S[i + 1] + w2 * S[i + 2])
            coef[i] += c * w0
            coef[i + 1] += c * w1
            coef[i + 2] += c * w2
        if ext:
            probs.append(min(1.0, max(0.0, val / val0)))
        else:
            probs.append(min(1.0, max(0.0, val / Phi)))
    return probs, coef



# ----------------------------------------------------------------------------- selection and certificates
def factor_small(n, plist):
    # prime factorization with multiplicity of n < 2^29 (plist covers every prime up to 2^14)
    fac = []
    for q in plist:
        if q * q > n:
            break
        if n % q == 0:
            v = 0
            while n % q == 0:
                n //= q
                v += 1
            fac.append((q, v))
    if n > 1:
        fac.append((n, 1))
    return fac


def split_cubic(r, rng, bits):
    # curve with X^3 + aX + b = (X - e1)(X - e2)(X - e3), distinct roots summing to zero
    while True:
        e1 = rng.getrandbits(bits) % r
        e2 = rng.getrandbits(bits) % r
        e3 = (-e1 - e2) % r
        if e1 != e2 and e1 != e3 and e2 != e3:
            return (e1 * e2 + e1 * e3 + e2 * e3) % r, (-e1 * e2 * e3) % r


def batch_orders(r, A, B, rng, bits):
    # BSGS orders with the two-point check [N]P' = O; None where the check fails
    P = [rand_point(r, a, b, rng, bits) for a, b in zip(A, B)]
    P2 = [rand_point(r, a, b, rng, bits) for a, b in zip(A, B)]
    t = bsgs_trace(r, A, P)
    cand = [r + 1 - ti for ti in t]
    # second-point check only for candidates: order in the Hasse interval and divisible by DIV
    idx = [k for k in range(len(A))
           if cand[k] > 0 and (r + 1 - cand[k]) ** 2 <= 4 * r and cand[k] % DIV == 0]
    Z = bmul_multi([A[k] for k in idx], [P2[k][0] for k in idx], [P2[k][1] for k in idx],
                   [cand[k] for k in idx], r)[0] if idx else []
    out = [None] * len(A)
    for j, k in enumerate(idx):
        if Z[j] is None:
            out[k] = cand[k]
    return out, P, P2


def strong_certificate(r, A, P, P2, N, plist):
    # True where N is the unique multiple of lcm(ord P, ord P') in the Hasse interval:
    # tier 1 finds a prime power q^v | N above the interval length with [N/q^v]P or [N/q^v]P' nonzero
    # (so that order is divisible by q^v); tier 2 computes the exact lcm by stripping primes.
    m = len(A)
    lim = 2 * isqrt(4 * r)
    ok = [False] * m
    pp = []
    for k in range(m):
        big = max((q ** v for q, v in factor_small(N[k], plist)), default=1)
        if big > lim:
            pp.append((k, N[k] // big))
    if pp:
        sub = [k for k, _ in pp]
        K = [c for _, c in pp]
        ZP = bmul_multi([A[k] for k in sub], [P[k][0] for k in sub], [P[k][1] for k in sub], K, r)[0]
        ZQ = bmul_multi([A[k] for k in sub], [P2[k][0] for k in sub], [P2[k][1] for k in sub], K, r)[0]
        for j, k in enumerate(sub):
            ok[k] = ZP[j] is not None or ZQ[j] is not None
    rest = [k for k in range(m) if not ok[k]]
    if rest:
        e = {k: N[k] for k in rest}
        facs = {k: [q for q, _ in factor_small(N[k], plist)] for k in rest}
        idx = dict.fromkeys(rest, 0)
        side = dict.fromkeys(rest, 0)
        act = list(rest)
        while act:
            for sd in (0, 1):
                sub2 = [k for k in act if side[k] == sd]
                if not sub2:
                    continue
                K = [e[k] // facs[k][idx[k]] for k in sub2]
                XX = P if sd == 0 else P2
                Z = bmul_multi([A[k] for k in sub2], [XX[k][0] for k in sub2],
                               [XX[k][1] for k in sub2], K, r)[0]
                for j, k in enumerate(sub2):
                    q = facs[k][idx[k]]
                    if Z[j] is None:
                        if sd == 0:
                            side[k] = 1
                        else:
                            e[k] //= q
                            side[k] = 0
                    else:
                        idx[k] += 1
                        side[k] = 0
            nxt = []
            for k in act:
                while idx[k] < len(facs[k]) and e[k] % facs[k][idx[k]] != 0:
                    idx[k] += 1
                if idx[k] < len(facs[k]):
                    nxt.append(k)
            act = nxt
        for k in rest:
            ok[k] = e[k] > lim
    return ok


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    primes_by_bits = {24: gen_primes(rng, 24, N_PER_SIZE), 28: gen_primes(rng, 28, N_PER_SIZE)}
    maxB = max(smoothness_bound(r, 2.0) for rs in primes_by_bits.values() for r in rs)
    all_primes = primes_upto(max(maxB, 1 << 14))
    plist = all_primes
    primes_small = [q for q in all_primes if q <= SMALL_LIMIT]

    data = []
    n_strong = 0
    for bits in (24, 28):
        for r in primes_by_bits[bits]:
            A, B, N = [], [], []
            tried = 0
            while len(A) < N_CURVES:
                bA, bB = [], []
                while len(bA) < BATCH:
                    a, b = split_cubic(r, rng, bits)
                    bA.append(a)
                    bB.append(b)
                tried += BATCH
                out, P, P2 = batch_orders(r, bA, bB, rng, bits)
                keep = [k for k in range(BATCH) if out[k] is not None and out[k] % DIV == 0]
                if not keep:
                    continue
                oks = strong_certificate(r, [bA[k] for k in keep], [P[k] for k in keep],
                                         [P2[k] for k in keep], [out[k] for k in keep], plist)
                for j, k in enumerate(keep):
                    if oks[j] and len(A) < N_CURVES:
                        A.append(bA[k])
                        B.append(bB[k])
                        N.append(out[k])
            assert len(N) == N_CURVES and all(n % DIV == 0 for n in N)
            n_strong += len(N)
            s = isqrt(4 * r)
            lo, L = r + 1 - s, 2 * s + 1
            rec = {"r": r, "bits": bits, "N": N, "tried": tried, "dens": {}}
            for u in US:
                Bnd = smoothness_bound(r, u)
                rem = sieve_window(lo, L, Bnd, all_primes)
                primorial = 1
                for q in all_primes:
                    if q <= SMALL_LIMIT:
                        continue
                    if q > Bnd:
                        break
                    primorial *= q
                prim2 = primorial * primorial
                k = 0
                for n in N:
                    sm = rem[n - lo] == 1
                    assert sm == is_smooth_indep(n, Bnd, primes_small, prim2)
                    k += sm
                slo = (r + 1 - s + DIV - 1) // DIV
                shi = (r + 1 + s) // DIV
                rem2 = sieve_window(slo, shi - slo + 1, Bnd, all_primes)
                rec["dens"][u] = {"B": Bnd, "k": k, "len": shi - slo + 1,
                                  "P": rem2.count(1) / (shi - slo + 1)}
            data.append(rec)
    t_data = time.time() - t0

    # ------------------------------------------------------------------ statistics
    n_tot = len(data) * N_CURVES
    stats = {}
    verdict = "inconclusive"
    for u in US:
        key = str(u)
        k = sum(rec["dens"][u]["k"] for rec in data)
        pred = sum(N_CURVES * rec["dens"][u]["P"] for rec in data)
        var = 0.0
        for rec in data:
            p = rec["dens"][u]["P"]
            var += N_CURVES * p * (1 - p) * (1 + N_CURVES / rec["dens"][u]["len"])
        z = (k - pred) / math.sqrt(var)
        gain = (k / n_tot) / (RANDOM_K[key] / 8000.0)
        k24 = sum(rec["dens"][u]["k"] for rec in data if rec["bits"] == 24)
        stats[key] = {"k": k, "k24": k24, "k28": k - k24, "frac": round(k / n_tot, 5),
                      "pred": round(pred, 2), "P12": round(pred / n_tot, 5),
                      "sd": round(math.sqrt(var), 2), "z": round(z, 3), "gain": round(gain, 4),
                      "random_k": RANDOM_K[key]}
        if z <= -3:
            verdict = "refutes"
    zs = [stats[str(u)]["z"] for u in US]
    if verdict != "refutes":
        if all(-2 <= z <= 3 for z in zs) and stats["3.0"]["gain"] >= G_MIN:
            verdict = "supports"
        else:
            verdict = "inconclusive"

    # secondary analysis: T-2720 cofactor model (exact l-smooth part removed for l <= 13;
    # cofactor treated as a random rough integer with exactly sieved densities), plain and with
    # the empirical tail law P(l | #E) ~ 1/(l-1) for r not= 1 mod l
    cof = {}
    for u in US:
        acc2 = {"plain": [0.0, 0.0, 0.0], "tail": [0.0, 0.0, 0.0]}
        for rec in data:
            grid = DensityGrid(rec["r"], rec["dens"][u]["B"], all_primes)
            for name, ext in (("plain", False), ("tail", True)):
                probs, coef = cofactor_probs(rec["N"], log(rec["r"]), COF_L, grid, ext=ext)
                a = acc2[name]
                a[0] += sum(probs)
                a[1] += sum(p * (1 - p) for p in probs)
                a[2] += sum(c * c * vv for c, vv in zip(coef, grid.var))
        k = stats[str(u)]["k"]
        for name in ("plain", "tail"):
            pr, va, vg = acc2[name]
            cof[name + "_" + str(u)] = {"pred": round(pr, 2), "z": round((k - pr) / math.sqrt(va + vg), 3),
                                        "obs_over_pred": round(k / pr, 4)}
    acc = {}
    for cls in (1, 2):
        pr = [rec for rec in data if rec["r"] % 3 == cls]
        tr = sum(rec["tried"] for rec in pr)
        acc["r_%d_mod_3" % cls] = {"primes": len(pr), "tried": tr, "kept": len(pr) * N_CURVES,
                                   "rate": round(len(pr) * N_CURVES / tr, 4) if tr else None,
                                   "unconditional": 0.5 if cls == 2 else 0.375}
    allN = [n for rec in data for n in rec["N"]]
    hist = {}
    for ell in (2, 3):
        c = [0] * 8
        for n in allN:
            v = 0
            while n % ell == 0 and v < 7:
                n //= ell
                v += 1
            c[v] += 1
        hist["v%d" % ell] = [round(x / n_tot, 4) for x in c]

    runtime = round(time.time() - t0, 2)
    result = {
        "task": TASK, "ok": True, "no_sub_sqrt_claim": True, "branch": "R278", "d": DIV,
        "primes": len(data), "primes_24": N_PER_SIZE, "primes_28": N_PER_SIZE,
        "curves": n_tot, "strong_certificates": n_strong,
        "k": {str(u): stats[str(u)]["k"] for u in US},
        "stats": stats, "acceptance": acc, "valuation_hist": hist, "cofactor_model": cof,
        "verdict": verdict, "runtime_s": runtime, "data_s": round(t_data, 2),
    }
    sys.stdout.write("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True) + "\n")
    if "--dump" in sys.argv:
        with open("t3678_dump.json", "w") as fh:
            json.dump({"r": [rec["r"] for rec in data], "bits": [rec["bits"] for rec in data],
                       "N": [rec["N"] for rec in data],
                       "P": {str(u): [rec["dens"][u]["P"] for rec in data] for u in US}}, fh)


if __name__ == "__main__":
    main()
