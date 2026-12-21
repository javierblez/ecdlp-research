#!/usr/bin/env python3
"""T-2720: auxiliary-curve B-smoothness density vs Dickman rho(u) (Maurer CDH-to-ECDLP).

Self-contained pure-stdlib verifier (no third-party modules). Steps:
  1. Build 40 certified primes r (20 at 24 bits, 20 at 28 bits) from a fixed seed
     (deterministic Miller-Rabin, valid for n < 3.3e24).
  2. Sample 200 random non-singular short Weierstrass curves E_aux/F_r per prime
     (8,000 curves) and compute the exact order #E_aux(F_r) by BSGS over the Hasse
     interval, with a second-point certificate [N]P' = O.
  3. Measure the B-smoothness fraction at u in {2.0, 2.5, 3.0} with B = floor(r^(1/u)),
     compare with Dickman rho(u) using 95% Wilson CIs, and apply the pre-registered
     supports / refutes / inconclusive rule exactly as written in the task.
     Smoothness comes from an exact sieve and is cross-checked by an independent
     method (trial division + primorial gcd).
  4. Explain the excess over rho(u):
       (a) finite-size local density: exact B-smooth density of a uniform integer in the
           same Hasse interval (sieved), instead of the asymptotic rho(u);
       (b) small-prime torsion bias: the small-prime factorization of #E_aux(F_r) is not
           that of a random integer. Counting F_r-roots of division polynomials gives
           P(2 | #E) = 2/3 (exact census: #3 roots = (r-1)(r-2)/6, #1 = r(r-1)/2, #0 = (r^2-1)/3),
           P(3 | #E) = 1/2 if r = 2 mod 3 and 3/8 if r = 1 mod 3. Cofactor model: strip the
           exact L-smooth part g of each order and treat the cofactor as a random L-rough
           integer near r/g, whose B-smooth density is obtained by Moebius inversion from a
           sieved density grid; an extended variant adds the empirical tail law
           P(l | #E) ~ 1/(l-1) for 13 < l <= B and r not= 1 (mod l).
       The division-polynomial moment identities behind 2/3, 1/2, 3/8 and 1/12 are tested
       directly (number of F_r-roots of psi_2 and psi_3 for every sampled curve), and the
       psi_2 census is checked exhaustively at two small primes.
No sub-sqrt(r) claim is made or implied (no_sub_sqrt_claim = true).
"""
import json
import math
import random
import sys
import time
from bisect import bisect_right
from math import gcd, isqrt, log

SEED = 20261221
US = (2.0, 2.5, 3.0)
RHO_REF = {2.0: 0.30685, 2.5: 0.13032, 3.0: 0.04861}
N_PER_SIZE = 20
N_CURVES = 200
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
SMALL_LIMIT = 1000
GRID_W = 4096
N_ROOTS3 = 50          # curves per prime for the psi_3 root count
COF_L = ((2,), (2, 3), (2, 3, 5), (2, 3, 5, 7), (2, 3, 5, 7, 11, 13))
LN2 = log(2.0)


# ----------------------------------------------------------------------------- primes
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


# ----------------------------------------------------------------------------- Dickman
def dickman(u):
    # rho on [1,3] from u*rho'(u) = -rho(u-1); composite Simpson on [2, u]
    if u <= 1.0:
        return 1.0
    if u <= 2.0:
        return 1.0 - log(u)
    n = 20000
    end = min(u, 3.0)
    total = 0.0
    for i in range(n + 1):
        t = 2.0 + (end - 2.0) * i / n
        f = (1.0 - log(t - 1.0)) / t
        w = 1 if i in (0, n) else (4 if i % 2 else 2)
        total += w * f
    return 1.0 - log(2.0) - total * (end - 2.0) / (3.0 * n)


def wilson(k, n, z=1.959963984540054):
    p = k / n
    den = 1.0 + z * z / n
    c = (p + z * z / (2 * n)) / den
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return [c - h, c + h]


def z_score(obs, th, n):
    return round((obs - th) / math.sqrt(max(th * (1 - th), 1e-12) / n), 2)


# ----------------------------------------------------------------------------- arithmetic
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


# ----------------------------------------------------------------------------- polynomials
def _trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def make_red(f, p):
    # f monic of degree d >= 2; red[k - d] = coefficients (length d) of x^k mod f, d <= k < 2d
    d = len(f) - 1
    xd = [(-c) % p for c in f[:-1]]
    red = [xd]
    for _ in range(d + 1, 2 * d):
        prev = red[-1]
        cur = [0] * d
        for i, c in enumerate(prev):
            if c:
                if i + 1 < d:
                    cur[i + 1] = c
                else:
                    for j, v in enumerate(xd):
                        cur[j] = (cur[j] + c * v) % p
        red.append(cur)
    return red


def poly_mulmod(a, b, red, p):
    d = len(red[0])
    acc = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                acc[i + j] = (acc[i + j] + ai * bj) % p
    for k in range(len(acc) - 1, d - 1, -1):
        c = acc[k]
        if c:
            acc[k] = 0
            for i, v in enumerate(red[k - d]):
                acc[i] = (acc[i] + c * v) % p
    return acc[:d]


def _mul_x(a, red, p):
    d = len(a)
    out = [0] * d
    for i in range(d - 1):
        out[i + 1] = a[i]
    c = a[-1]
    if c:
        for j, v in enumerate(red[0]):
            out[j] = (out[j] + c * v) % p
    return out


def poly_pow_x_mod(e, red, p):
    # x^e mod f
    d = len(red[0])
    res = [1] + [0] * (d - 1)
    for bit in bin(e)[2:]:
        res = poly_mulmod(res, res, red, p)
        if bit == "1":
            res = _mul_x(res, red, p)
    return res


def poly_gcd(a, b, p):
    a, b = _trim(a[:]), _trim(b[:])
    while b != [0]:
        inv = pow(b[-1], p - 2, p)
        b = [c * inv % p for c in b]
        a = a[:]
        while len(a) >= len(b) and a != [0]:
            c = a[-1]
            sh = len(a) - len(b)
            if c:
                for i, bc in enumerate(b):
                    a[sh + i] = (a[sh + i] - c * bc) % p
            _trim(a)
        a, b = b, a
    return a


def count_roots(f, p):
    # number of distinct roots in F_p of a squarefree polynomial f (low coefficients first)
    f = [c % p for c in f]
    _trim(f)
    d = len(f) - 1
    red = make_red([c * pow(f[-1], p - 2, p) % p for c in f], p)
    xp = poly_pow_x_mod(p, red, p)
    g = poly_gcd([(xp[i] - (1 if i == 1 else 0)) % p for i in range(d)], f, p)
    return len(g) - 1


# ----------------------------------------------------------------------------- sieve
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


def psi2_root_census(p):
    # exhaustive: number of F_p-roots of X^3 + aX + b over all non-singular (a, b) in F_p^2
    cnt = bytearray(p * p)
    for x in range(p):
        x3 = x * x % p * x % p
        for a in range(p):
            cnt[a * p + (-x3 - a * x) % p] += 1
    c = [0, 0, 0, 0]
    for a in range(p):
        a3 = 4 * a * a % p * a % p
        for b in range(p):
            if (a3 + 27 * b * b) % p:
                c[cnt[a * p + b]] += 1
    return c


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    # exact finite-p identity behind P(2 | #E) = 2/3 (checked exhaustively at two small primes):
    #   #{3 roots} = (p-1)(p-2)/6, #{1 root} = p(p-1)/2, #{0 roots} = (p^2-1)/3
    small_p = {}
    for p in (1009, 1013):
        c = psi2_root_census(p)
        assert c == [(p * p - 1) // 3, p * (p - 1) // 2, 0, (p - 1) * (p - 2) // 6], (p, c)
        small_p[str(p)] = c
    primes_by_bits = {24: gen_primes(rng, 24, N_PER_SIZE), 28: gen_primes(rng, 28, N_PER_SIZE)}
    rho = {u: dickman(u) for u in US}
    for u in US:
        assert abs(rho[u] - RHO_REF[u]) < 5e-6, (u, rho[u])
    maxB = max(smoothness_bound(r, 2.0) for rs in primes_by_bits.values() for r in rs)
    all_primes = primes_upto(maxB)
    primes_small = [q for q in all_primes if q <= SMALL_LIMIT]

    data = []
    n_cross = 0
    t_bsgs = 0.0
    for bits in (24, 28):
        for r in primes_by_bits[bits]:
            A, B = [], []
            while len(A) < N_CURVES:
                a = rng.getrandbits(bits) % r
                b = rng.getrandbits(bits) % r
                if (4 * a * a % r * a + 27 * b * b) % r != 0:
                    A.append(a)
                    B.append(b)
            t1 = time.time()
            N = curve_orders(r, A, B, rng, bits)
            t_bsgs += time.time() - t1
            S = isqrt(4 * r)
            lo, L = r + 1 - S, 2 * S + 1
            tot_even = len(range((0 - lo) % 2, L, 2))
            rec = {"r": r, "bits": bits, "A": A, "B": B, "N": N, "dens": {}}
            for u in US:
                Bnd = smoothness_bound(r, u)
                rem = sieve_window(lo, L, Bnd, all_primes)
                smooth_idx = [i for i, v in enumerate(rem) if v == 1]
                smooth_set = set(lo + i for i in smooth_idx)
                # independent cross-check: all 200 curve orders + ~64 sampled integers
                primorial = 1
                for q in all_primes:
                    if q <= SMALL_LIMIT:
                        continue
                    if q > Bnd:
                        break
                    primorial *= q
                prim2 = primorial * primorial
                for Ni in N:
                    assert (Ni in smooth_set) == is_smooth_indep(Ni, Bnd, primes_small, prim2)
                    n_cross += 1
                for i in range(0, L, max(1, L // 64)):
                    assert (rem[i] == 1) == is_smooth_indep(lo + i, Bnd, primes_small, prim2)
                    n_cross += 1
                sm_even = sum(1 for i in smooth_idx if (lo + i) % 2 == 0)
                rec["dens"][u] = {"B": Bnd, "n_smooth": len(smooth_idx), "L": L,
                                  "sm_even": sm_even, "tot_even": tot_even,
                                  "k": sum(1 for Ni in N if Ni in smooth_set)}
            data.append(rec)
    t_data = time.time() - t0

    # ------------------------------------------------------------------ division-polynomial roots
    roots = {"psi2": [0, 0, 0, 0]}
    roots3 = {"r_1_mod": [0] * 5, "r_not_1_mod": [0] * 5}
    for rec in data:
        r = rec["r"]
        cls = "r_1_mod" if r % 3 == 1 else "r_not_1_mod"
        for j, (a, b, Ni) in enumerate(zip(rec["A"], rec["B"], rec["N"])):
            n2 = count_roots([b, a, 0, 1], r)                      # psi_2 / 4, every curve
            roots["psi2"][n2] += 1
            assert (Ni % 2 == 0) == (n2 >= 1)                      # 2 | #E  <=>  rational 2-torsion
            if j >= N_ROOTS3:
                continue
            n3 = count_roots([(-a * a) % r, 12 * b % r, 6 * a % r, 0, 3], r)   # psi_3, subsample
            roots3[cls][n3] += 1
            if cls == "r_not_1_mod":
                assert (Ni % 3 == 0) == (n3 >= 1)                 # X in {0,2}; X = 2 <=> 3 | #E
            else:
                assert Ni % 3 != 0 or n3 in (1, 4)                # X in {0,1,4}; 3 | #E => X in {1,4}
    t_roots = time.time() - t0
    n2t = sum(roots["psi2"])
    rt = {
        "psi2_curves": n2t,
        "psi2_frac": [round(c / n2t, 4) for c in roots["psi2"]],
        "psi2_theory": [round(1.0 / 3, 4), 0.5, 0.0, round(1.0 / 6, 4)],
        "psi2_z": [z_score(c / n2t, th, n2t) for c, th in zip(roots["psi2"], (1.0 / 3, 0.5, 0.0, 1.0 / 6))],
    }
    # r = 2 mod 3: eigenvalues +-1 when t = 0 (2 stable lines), else none -> X in {0,2}
    # r = 1 mod 3: t = +-2 gives a scalar (X=4) or Jordan (X=1) Frobenius on E[3], t = 0 inert;
    #   first and second moments of the root count give P(scalar) = 1/24, P(Jordan) = 1/3 per sign
    for cls, th in (("r_not_1_mod", (0.5, 0.0, 0.5, 0.0, 0.0)), ("r_1_mod", (0.25, 2.0 / 3, 0.0, 0.0, 1.0 / 12))):
        nc = sum(roots3[cls])
        rt["psi3_" + cls] = {
            "curves": nc,
            "frac": [round(c / nc, 4) for c in roots3[cls]],
            "theory": [round(v, 4) for v in th],
            "z": [z_score(c / nc, t, nc) for c, t in zip(roots3[cls], th)],
        }

    # ------------------------------------------------------------------ pre-registered rule
    n_tot = len(data) * N_CURVES
    n_half = n_tot // 2
    stats = {}
    supports_u = 0
    refutes_u = 0
    for u in US:
        k = sum(rec["dens"][u]["k"] for rec in data)
        k24 = sum(rec["dens"][u]["k"] for rec in data if rec["bits"] == 24)
        k28 = k - k24
        frac = k / n_tot
        ratio = frac / RHO_REF[u]
        ci = wilson(k, n_tot)
        covers = ci[0] <= RHO_REF[u] <= ci[1]
        refute = ci[0] > 1.40 * RHO_REF[u] or ci[1] < 0.60 * RHO_REF[u]
        stats[u] = {
            "rho": RHO_REF[u], "k": k, "frac": round(frac, 5), "ratio": round(ratio, 4),
            "ci95": [round(c, 5) for c in ci], "covers_rho": covers, "refutes_u": refute,
            "k24": k24, "ratio_24": round(k24 / n_half / RHO_REF[u], 4),
            "k28": k28, "ratio_28": round(k28 / n_half / RHO_REF[u], 4),
            "ci95_24": [round(c, 5) for c in wilson(k24, n_half)],
            "ci95_28": [round(c, 5) for c in wilson(k28, n_half)],
        }
        if 0.75 <= ratio <= 1.25 and covers:
            supports_u += 1
        if refute:
            refutes_u += 1
    if all(0.75 <= stats[u]["ratio"] <= 1.25 for u in US) and supports_u >= 2:
        verdict = "supports"
    elif refutes_u >= 1:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    # ------------------------------------------------------------------ decomposition
    model = {}
    for u in US:
        K = stats[u]["k"]
        rows = {}
        pred_unif = var_unif = 0.0
        pred_t2 = var_t2 = 0.0
        for rec in data:
            d = rec["dens"][u]
            S0 = d["n_smooth"] / d["L"]
            pred_unif += N_CURVES * S0
            var_unif += N_CURVES * S0 * (1 - S0)
            Se = d["sm_even"] / d["tot_even"]
            So = (d["n_smooth"] - d["sm_even"]) / (d["L"] - d["tot_even"])
            pe = (2.0 / 3.0) * Se + (1.0 / 3.0) * So
            pred_t2 += N_CURVES * pe
            var_t2 += N_CURVES * pe * (1 - pe) + N_CURVES * (2.0 / 9.0) * (Se - So) ** 2
        rows["pred_uniform"] = round(pred_unif, 2)
        rows["z_uniform"] = round((K - pred_unif) / math.sqrt(var_unif), 3)
        rows["pred_parity_theory"] = round(pred_t2, 2)
        rows["z_parity_theory"] = round((K - pred_t2) / math.sqrt(var_t2), 3)
        base = pred_unif
        variants = [("L" + "_".join(str(e) for e in Lp), Lp, False) for Lp in COF_L]
        variants.append(("L13_tail", COF_L[-1], True))
        acc = {name: [0.0, 0.0, 0.0] for name, _, _ in variants}
        for rec in data:
            grid = DensityGrid(rec["r"], rec["dens"][u]["B"], all_primes)
            lr = log(rec["r"])
            for name, Lp, is_ext in variants:
                probs, coef = cofactor_probs(rec["N"], lr, Lp, grid, ext=is_ext)
                a = acc[name]
                a[0] += sum(probs)
                a[1] += sum(p * (1 - p) for p in probs)
                a[2] += sum(c * c * vv for c, vv in zip(coef, grid.var))
        for name, Lp, is_ext in variants:
            pred, var, vgrid = acc[name]
            rows["pred_" + name] = round(pred, 2)
            rows["z_" + name] = round((K - pred) / math.sqrt(var + vgrid), 3)
            rows["ratio_" + name] = round(pred / (n_tot * RHO_REF[u]), 4)
            rows["explained_" + name] = round((pred - base) / (K - base), 4)
        rows["ratio_uniform"] = round(pred_unif / (n_tot * RHO_REF[u]), 4)
        rows["ratio_parity_theory"] = round(pred_t2 / (n_tot * RHO_REF[u]), 4)
        rows["ratio_obs"] = round(K / (n_tot * RHO_REF[u]), 4)
        rows["obs_over_uniform"] = round(K / pred_unif, 4)
        model[u] = rows
    t_model = time.time() - t0

    # ------------------------------------------------------------------ torsion facts
    allN = [Ni for rec in data for Ni in rec["N"]]
    tor = {"even_frac": round(sum(1 for v in allN if v % 2 == 0) / n_tot, 4),
           "even_frac_theory": round(2.0 / 3, 4),
           "even_z": z_score(sum(1 for v in allN if v % 2 == 0) / n_tot, 2.0 / 3, n_tot)}
    for ell in (2, 3, 5, 7):
        c = [0] * 7
        for v in allN:
            k = 0
            while v % ell == 0 and k < 6:
                v //= ell
                k += 1
            c[k] += 1
        tor["v%d_hist" % ell] = [round(x / n_tot, 4) for x in c]
        tor["v%d_hist_random" % ell] = [round((ell - 1) / ell ** (k + 1), 4) for k in range(6)] + [round(1.0 / ell ** 6, 4)]
    for ell in (3, 5, 7, 11, 13):
        for name, mod in (("r_1_mod", 1), ("r_not_1_mod", None)):
            sub = [Ni for rec in data if (rec["r"] % ell == 1 if mod else rec["r"] % ell != 1) for Ni in rec["N"]]
            d = sum(1 for v in sub if v % ell == 0)
            ent = {"curves": len(sub), "div_frac": round(d / len(sub), 4), "random": round(1.0 / ell, 4)}
            if ell == 3:
                th = 0.5 if mod is None else 0.375
                ent["theory"] = th
                ent["z"] = z_score(d / len(sub), th, len(sub))
                # full law of #E mod 3 (twist symmetry t -> -t gives the other residues)
                law = [sum(1 for v in sub if v % 3 == c) / len(sub) for c in range(3)]
                thlaw = (0.5, 0.25, 0.25) if mod is None else (0.375, 0.375, 0.25)
                ent["law_N_mod_3"] = [round(x, 4) for x in law]
                ent["law_theory"] = [round(x, 4) for x in thlaw]
                ent["law_z"] = [z_score(law[c], thlaw[c], len(sub)) for c in range(3)]
            tor["ell%d_%s" % (ell, name)] = ent
    # aggregate test of the tail law P(ell | #E) ~ 1/(ell-1) for r not= 1 (mod ell), 13 < ell <= 250
    tail = [q for q in all_primes if 13 < q <= 250]
    T_obs = T_rand = T_tor = v_tor = 0.0
    for rec in data:
        r = rec["r"]
        cnt = dict.fromkeys(tail, 0)
        for Ni in rec["N"]:
            for q in tail:
                if Ni % q == 0:
                    cnt[q] += 1
        for q in tail:
            p_tor = 1.0 / (q - 1) if r % q != 1 else 1.0 / q
            T_obs += cnt[q]
            T_rand += N_CURVES / q
            T_tor += N_CURVES * p_tor
            v_tor += N_CURVES * p_tor * (1 - p_tor)
    tor["tail_divisibility_13_to_250"] = {
        "primes": len(tail), "observed": int(T_obs), "random_model": round(T_rand, 1),
        "torsion_model": round(T_tor, 1),
        "z_random": round((T_obs - T_rand) / math.sqrt(v_tor), 2),
        "z_torsion": round((T_obs - T_tor) / math.sqrt(v_tor), 2)}

    runtime = round(time.time() - t0, 2)
    result = {
        "task": "T-2720", "ok": True, "no_sub_sqrt_claim": True,
        "primes": len(data), "primes_24": N_PER_SIZE, "primes_28": N_PER_SIZE,
        "curves": n_tot, "bsgs_two_point_certified": n_tot, "smoothness_cross_checks": n_cross,
        "k": {str(u): stats[u]["k"] for u in US},
        "stats": {str(u): stats[u] for u in US},
        "model": {str(u): model[u] for u in US},
        "division_polynomial_roots": rt, "psi2_census_small_p": small_p, "torsion": tor,
        "verdict": verdict,
        "runtime_s": runtime, "bsgs_s": round(t_bsgs, 2), "data_s": round(t_data, 2),
        "roots_s": round(t_roots - t_data, 2), "model_s": round(t_model - t_roots, 2),
    }
    sys.stdout.write("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True) + "\n")
    if "--dump" in sys.argv:
        with open("t2720_dump.json", "w") as fh:
            json.dump({"primes": primes_by_bits,
                       "data": [{"r": rec["r"], "bits": rec["bits"], "A": rec["A"], "B": rec["B"],
                                 "N": rec["N"]} for rec in data]}, fh)


if __name__ == "__main__":
    main()
