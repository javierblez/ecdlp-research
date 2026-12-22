#!/usr/bin/env python3
"""T-4550 verifier (pure stdlib): auxiliary curves with 48 | #E against the cofactor model.

Input: curves48.b64 = base64(zlib(8000 records of 16 bytes "<IIII": e1, e2, e3, N)) and
rejected48.b64 = base64(zlib(the orders N of the rejected eligible trials with 3 | #E, 4 bytes each, in replay order)).
For prime index p (0..39) the records p*200..p*200+199 are the kept curves, in selection order.

Selection replay. Primes are the 40 of S-04309 (random.Random(20261221), 20 at 24 bits then 20
at 28 bits, n = getrandbits(bits) | 2^(bits-1) | 1, distinct primes). Trial t of prime p draws
e1 and e2 from SHAKE-256(b"T3723|p|t|i") by rejection sampling, uniform in Z/rZ, and e3 = -e1 - e2.
A trial is a curve when the three are distinct; it is halving-eligible when some 2-torsion point (ei, 0) has
ei - ej and ei - ek both nonzero squares (then E[2] is rational and 8 | #E). An eligible trial is
kept when 3 | #E and 16 | #E (48 | #E).  A rejected eligible trial either has 3 not dividing #E
(proved by the two polynomial gcds) or has 3 | #E but 16 not dividing #E (proved by a certified
order N with v2(N) = 3; rejected48.b64 lists those orders in replay order).  The verifier replays the trials, checks every kept record's certificate
([N]P = [N]P' = O, exact orders of P and P', lcm above the Hasse-interval length, N in the
interval, 24 | N) and proves every rejected eligible trial has 3 -| #E (no x in F_r with psi3(x) = 0 and
x^3 + a x + b a nonzero square, by two polynomial gcds).

Model. For each kept order N: g = exact 13-smooth part, x = N/g; the model probability p_i is
the sieved density of B-smooth numbers among 13-rough integers near x (window sieve, geometric
grid in x, linear interpolation in log x), with B = floor(r^(1/u)). C(u) = sum p_i,
z(u) = (k48(u) - C(u)) / sqrt(sum p_i (1 - p_i)). No refitting.
"""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib

SEED = 20261221
N_PER = 200
US = (2.0, 2.5, 3.0)
RANDOM_K = {2.0: 2589, 2.5: 1167, 3.0: 473}      # verified random baseline of S-04309
K24 = {2.0: 3973, 2.5: 2237, 3.0: 1130}          # verified 24 | #E profile of T-3723
DIVISOR = 48
T3678_RATE = {1: 0.3286, 2: 0.3953}               # split cubics without the halving condition
MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
SMALL_PRIMES = []                                 # primes up to 10^5, filled in main()


# ----------------------------------------------------------------------------- arithmetic
def is_prime(n):
    if n < 2:
        return False
    for q in MR:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def gen_primes(rng, bits, count):
    """The prime generator of S-04309, so that the primes coincide with the baseline."""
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
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n + 1) if sieve[i]]


def iroot(n, k):
    """Largest integer y with y^k <= n."""
    x = int(round(n ** (1.0 / k)))
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def smooth_bound(r, u):
    """B = floor(r^(1/u)) in exact integer arithmetic."""
    if u == 2.0:
        return iroot(r, 2)
    if u == 2.5:
        return iroot(r * r, 5)
    if u == 3.0:
        return iroot(r, 3)
    raise ValueError(u)


def legendre(d, p):
    d %= p
    if d == 0:
        return 0
    return 1 if pow(d, (p - 1) // 2, p) == 1 else -1


def halvable(e, r):
    """Some 2-torsion point (ei, 0) has both differences nonzero squares. Checked against brute
    force on 31311 cases for p <= 97 (always agrees, and then 8 | #E)."""
    return any(legendre(e[i] - e[(i + 1) % 3], r) == 1 and legendre(e[i] - e[(i + 2) % 3], r) == 1
               for i in range(3))


def trial_roots(r, pidx, tidx):
    """e1, e2 uniform in Z/rZ by rejection sampling on 64-bit SHAKE-256 words, e3 = -e1 - e2,
    so that e1 + e2 + e3 = 0 and y^2 = (x - e1)(x - e2)(x - e3) = x^3 + a x + b."""
    out = []
    lim = (1 << 64) // r * r
    for i in range(2):
        stream = hashlib.shake_256(b"T3723|%d|%d|%d|" % (pidx, tidx, i)).digest(64)
        for k in range(8):
            w = int.from_bytes(stream[8 * k:8 * k + 8], "little")
            if w < lim:
                out.append(w % r)
                break
        else:
            raise RuntimeError("rejection sampling exhausted")
    out.append((-out[0] - out[1]) % r)
    return out


def curve_coeffs(e, r):
    a = (e[0] * e[1] + e[0] * e[2] + e[1] * e[2]) % r
    b = (-e[0] * e[1] * e[2]) % r
    return a, b


# ----------------------------------------------------------------------------- curves
def ec_add(p, a, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        l = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        l = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)


def ec_mul(p, a, k, P):
    if k < 0:
        R = ec_mul(p, a, -k, P)
        return None if R is None else (R[0], (p - R[1]) % p)
    R, Q = None, P
    while k:
        if k & 1:
            R = ec_add(p, a, R, Q)
        Q = ec_add(p, a, Q, Q)
        k >>= 1
    return R


def sqrt_mod(a, p):
    """Tonelli-Shanks."""
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = next(z for z in range(2, p) if legendre(z, p) == -1)
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    assert r * r % p == a
    return r


def iter_points(r, a, b):
    """Curve points in order of x = 1, 2, ..., y the smaller square root."""
    x = 0
    while True:
        x += 1
        rhs = (x * x * x + a * x + b) % r
        if rhs and legendre(rhs, r) == 1:
            y = sqrt_mod(rhs, r)
            yield (x, min(y, r - y))


def factorize(n):
    """Distinct prime factors: trial division, then Miller-Rabin and Pollard rho."""
    out = []
    for q in SMALL_PRIMES:
        if q * q > n:
            break
        if n % q == 0:
            out.append(q)
            while n % q == 0:
                n //= q
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            out.append(m)
            continue
        x, y, c, d = 2, 2, 1, 1
        while d == 1:
            x = (x * x + c) % m
            y = (y * y + c) % m
            y = (y * y + c) % m
            d = math.gcd(abs(x - y), m)
        stack += [d, m // d]
    return sorted(out)


def point_order(r, a, N, P, qs):
    """Exact order of P given [N]P = O and the distinct primes qs of N."""
    assert ec_mul(r, a, N, P) is None
    o = N
    for q in qs:
        while o % q == 0 and ec_mul(r, a, o // q, P) is None:
            o //= q
    return o


# ----------------------------------------------------------------------------- 3-torsion test
def pmod(f, g, r):
    f = f[:]
    inv = pow(g[-1], -1, r)
    while len(f) >= len(g) and f:
        c = f[-1] * inv % r
        sh = len(f) - len(g)
        if c:
            for i in range(len(g)):
                f[sh + i] = (f[sh + i] - c * g[i]) % r
        while f and f[-1] == 0:
            f.pop()
    return f


def pmul_mod(f, g, m, r):
    raw = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                raw[i + j] = (raw[i + j] + x * y) % r
    return pmod(raw, m, r)


def pgcd(f, g, r):
    while g:
        f, g = g, pmod(f, g, r)
    return f


def ppow_mod(f, e, m, r):
    """f^e modulo m, with f already reduced."""
    h, base = [1], pmod(f, m, r)
    while e:
        if e & 1:
            h = pmul_mod(h, base, m, r)
        base = pmul_mod(base, base, m, r)
        e >>= 1
    return h


def _sub_x(h, r):
    """h(x) - x for a polynomial h of degree below 4, stripped."""
    h = h + [0] * (2 - len(h))
    h[1] = (h[1] - 1) % r
    while h and h[-1] == 0:
        h.pop()
    return h


def _sub_1(h, r):
    """h(x) - 1, stripped."""
    h = h + [0] * (1 - len(h))
    h[0] = (h[0] - 1) % r
    while h and h[-1] == 0:
        h.pop()
    return h


def has_rational_3_torsion(r, a, b):
    """3 | #E iff the curve has a point of order 3: some x in F_r with psi3(x) = 0 and
    x^3 + a x + b a nonzero square.  psi3 = 3x^4 + 6a x^2 + 12 b x - a^2 (its vanishing at x is
    necessary, not sufficient).  Two gcds: psi3 with x^r - x for the roots that lie in F_r,
    then that gcd with (x^3 + a x + b)^((r-1)/2) - 1 for the quadratic character."""
    psi = [(-a * a) % r, 12 * b % r, 6 * a % r, 0, 3]
    g1 = pgcd(psi, _sub_x(ppow_mod([0, 1], r, psi, r), r), r)
    if len(g1) <= 1:
        return False
    h = ppow_mod([b % r, a % r, 0, 1], (r - 1) // 2, g1, r)
    return len(pgcd(g1, _sub_1(h, r), r)) > 1


# ----------------------------------------------------------------------------- order search (generator)
def _neg(r, P):
    return None if P is None else (P[0], (r - P[1]) % r)


def trace_candidates(r, a, P):
    """All N = r + 1 - t in the Hasse interval with N = 0 (mod 8) and [N]P = O: the traces
    t = r + 1 (mod 8) with [t]P = [r + 1]P, by baby-step giant-step with step 8."""
    s = iroot(4 * r, 2)
    R = ec_mul(r, a, r + 1, P)
    t0 = (r + 1) % 8
    kmin = -((s + t0) // 8)
    kmax = (s - t0) // 8
    n = kmax - kmin + 1
    m = iroot(n, 2) + 1
    P8 = ec_mul(r, a, 8, P)
    table, cur = {}, None
    for j in range(m):
        table.setdefault(cur, []).append(j)
        cur = ec_add(r, a, cur, P8)
    T = ec_add(r, a, R, _neg(r, ec_mul(r, a, t0 + 8 * kmin, P)))
    G, Pm, out = None, ec_mul(r, a, 8 * m, P), []
    for i in range((kmax - kmin) // m + 1):
        X = ec_add(r, a, T, _neg(r, G))
        for j in table.get(X, ()):
            out.append(r + 1 - (t0 + 8 * (kmin + j + i * m)))
        G = ec_add(r, a, G, Pm)
    return out


def find_order(r, a, b, max_points=64):
    """(N, candidates): N = #E(F_r) when the only multiple of 8 in the Hasse interval that kills
    every curve point is unique; N is None when candidates remain, which means the group exponent
    is at most the Hasse-interval length and no point-order certificate can exist."""
    cands = None
    for i, P in enumerate(iter_points(r, a, b)):
        if i >= max_points:
            break
        if cands is None:
            cands = trace_candidates(r, a, P)
        else:
            cands = [N for N in cands if ec_mul(r, a, N, P) is None]
        if cands is not None and len(cands) == 1:
            return cands[0], cands
    assert cands
    return None, cands


# ----------------------------------------------------------------------------- certificates
def hasse(r):
    s = iroot(4 * r, 2)
    return r + 1 - s, r + 1 + s, 2 * s


def qs_big(r, N):
    """1 when N has a prime factor above the Hasse-interval length, else 0."""
    return 1 if max(factorize(N)) > hasse(r)[2] else 0


def certify_v2_is_3(r, e, N):
    """True when N = #E(F_r) is certified with v2(N) = 3: N in the Hasse interval, N = 24 (mod 48),
    and either some point P has [N]P = O and [N/q]P != O for a prime factor q of N above the
    Hasse-interval length (so the order of P is at least q and N is the only possible multiple of
    it in the interval), or the two-point exact-order certificate holds."""
    lo, hi, length = hasse(r)
    if not (lo <= N <= hi) or N % 48 != 24 or len(set(e)) != 3 or sum(e) % r:
        return False
    a, b = curve_coeffs(e, r)
    qs = factorize(N)
    big = [q for q in qs if q > length]
    if big:
        P = next(iter_points(r, a, b))
        q = max(big)
        return ec_mul(r, a, N, P) is None and ec_mul(r, a, N // q, P) is not None
    cert = certify(r, e, N, mod=48, rem=24)
    return cert is not None and cert[0]


def certify(r, e, N, max_points=64, mod=DIVISOR, rem=0):
    """(True, lcm, npoints) when N = #E(F_r) is certified: N = rem (mod mod) inside the Hasse interval
    and the exact orders of enough curve points have lcm above the interval length, so N is the
    only multiple of that lcm in the interval. (False, lcm) if max_points do not suffice, None
    if N fails a basic condition or kills no point."""
    lo, hi, length = hasse(r)
    if not (lo <= N <= hi) or N % mod != rem or len(set(e)) != 3 or sum(e) % r:
        return None
    a, b = curve_coeffs(e, r)
    qs = factorize(N)
    lcm = 1
    for i, P in enumerate(iter_points(r, a, b)):
        if i >= max_points:
            break
        if ec_mul(r, a, N, P) is not None:
            return None
        o = point_order(r, a, N, P, qs)
        lcm = lcm * o // math.gcd(lcm, o)
        if i >= 1 and lcm > length:            # at least the two points P and P'
            return True, lcm, i + 1
    return False, lcm, max_points


# ----------------------------------------------------------------------------- smoothness and sieves
def is_smooth_cross(N, B, primes):
    """Independent B-smoothness test: trial division by the primes <= min(1000, B), then one gcd
    with the squared primorial of the primes in (min(1000, B), B] (empty when B <= 1000)."""
    lim = min(1000, B)
    m, prim2 = N, 1
    for q in primes:
        if q > B:
            break
        if q <= lim:
            while m % q == 0:
                m //= q
        else:
            prim2 *= q * q
    return m == 1 or math.gcd(m, prim2) == m


def p_div_density(r, B, primes):
    """(density, count, total) of B-smooth multiples of DIVISOR in the Hasse interval, exact sieve."""
    lo, hi, _ = hasse(r)
    k_lo = -(-lo // DIVISOR)
    res = list(range(k_lo, hi // DIVISOR + 1))
    for q in primes:
        if q > B:
            break
        st = (-k_lo) % q
        for _ in range(30):
            seg = res[st::q]
            new = [v // q if v % q == 0 else v for v in seg]
            if new == seg:
                break
            res[st::q] = new
    c = sum(1 for v in res if v == 1)
    return c / len(res), c, len(res)


class DensityGrid:
    """Sieved density of B-smooth numbers among 13-rough integers on a geometric grid (8 points
    per octave).  Each grid point sieves the window of +-25 percent around x, capped at 32768
    integers; the 13-rough numbers are divided by every prime p in (13, B] with all powers p^e
    below the window top; the density is the fraction of them that become 1."""

    def __init__(self, points_per_octave=8, gmin=32, gmax=248):
        self.ppo, self.gmin, self.gmax = points_per_octave, gmin, gmax
        self.cache, self.sieves = {}, 0
        self.prime_list = primes_upto(1 << 15)

    def _sieve(self, g, Bs):
        x = 2.0 ** (g / self.ppo)
        W = int(min(32768, max(256, x // 2)))      # +-25 percent of x, capped at 32768
        start = max(2, int(x - W // 2))
        res = list(range(start, start + W))
        rough = bytearray(W)
        for q in (2, 3, 5, 7, 11, 13):
            st = (-start) % q
            rough[st::q] = b"\x01" * ((W - 1 - st) // q + 1)
        nrough = W - rough.count(1)
        cnt, out, Bi, top = 0, {}, 0, start + W
        for p in self.prime_list:
            while Bi < len(Bs) and Bs[Bi] < p:       # all primes <= Bs[Bi] are done
                out[Bs[Bi]] = cnt / nrough
                Bi += 1
            if Bi >= len(Bs):
                break
            if p <= 13:
                continue
            st, pe = (-start) % p, p
            while pe < top:                            # divide out every power p^e < top
                seg, rseg = res[st::p], rough[st::p]
                new = [v // p if v % p == 0 else v for v in seg]
                cnt += sum(1 for u, v, f in zip(new, seg, rseg) if u == 1 and v != 1 and not f)
                res[st::p] = new
                pe *= p
        while Bi < len(Bs):
            out[Bs[Bi]] = cnt / nrough
            Bi += 1
        self.sieves += 1
        return out

    def densities(self, xs, Bs):
        """Per x: {B: density}, linear between the two neighbouring grid points in log x."""
        need, gidx = {}, []
        for x in xs:
            if x < 2.0 ** (self.gmin / self.ppo):
                gidx.append(None)
                continue
            lg = math.log2(x) * self.ppo
            g0 = min(max(int(math.floor(lg)), self.gmin), self.gmax - 1)
            gidx.append((g0, lg - g0))
            need.setdefault(g0, True)
            need.setdefault(g0 + 1, True)
        for g in need:
            if g not in self.cache:
                self.cache[g] = self._sieve(g, Bs)
        out = []
        for x, gi in zip(xs, gidx):
            if gi is None:
                out.append({B: 1.0 for B in Bs})
            else:
                g0, f = gi
                out.append({B: (1 - f) * self.cache[g0][B] + f * self.cache[g0 + 1][B] for B in Bs})
        return out


# ----------------------------------------------------------------------------- main
def main():
    global SMALL_PRIMES
    t0 = time.time()
    rng = random.Random(SEED)
    primes = gen_primes(rng, 24, 20) + gen_primes(rng, 28, 20)
    assert len(primes) == 40 and len(set(primes)) == 40
    assert all(is_prime(r) and r.bit_length() == b for r, b in zip(primes, [24] * 20 + [28] * 20))
    SMALL_PRIMES = primes_upto(100000)
    raw = zlib.decompress(base64.b64decode(open("curves48.b64").read().strip()))
    assert len(raw) == 16 * 40 * N_PER
    recs = [struct.unpack_from("<IIII", raw, 16 * i) for i in range(40 * N_PER)]
    rawr = zlib.decompress(base64.b64decode(open("rejected48.b64").read().strip()))
    assert len(rawr) % 4 == 0
    rejected = [struct.unpack_from("<I", rawr, 4 * i)[0] for i in range(len(rawr) // 4)]
    ri = 0

    # self-test of the 3-torsion test against brute-force point counts on small fields
    for sp, cases in ((101, 150), (1009, 60)):
        rr = random.Random(sp)
        for _ in range(cases):
            a, b = rr.randrange(sp), rr.randrange(1, sp)
            if (4 * a ** 3 + 27 * b * b) % sp == 0:
                continue                               # singular curves are outside the theory
            n = 1 + sum(1 if (x * x * x + a * x + b) % sp == 0 else 2
                        for x in range(sp) if legendre((x * x * x + a * x + b) % sp, sp) != -1)
            assert (n % 3 == 0) == has_rational_3_torsion(sp, a, b), (sp, a, b, n)

    orders, facs = [], []
    tried = eligible = kept = noncertifiable = rejected_v2 = 0
    stat = {1: [0, 0, 0], 2: [0, 0, 0]}       # r mod 3 -> [eligible, with 3 | #E, kept]
    lcm_ratio_min, points_hist = None, {}
    fast_cert = 0
    for pidx, r in enumerate(primes):
        kept_recs = recs[pidx * N_PER:(pidx + 1) * N_PER]
        ki = tidx = 0
        cls = r % 3
        while ki < N_PER:
            e = trial_roots(r, pidx, tidx)
            tidx += 1
            if len(set(e)) != 3:
                continue
            tried += 1
            if not halvable(e, r):
                continue
            eligible += 1
            stat[cls][0] += 1
            a, b = curve_coeffs(e, r)
            has3 = has_rational_3_torsion(r, a, b)
            if ki < N_PER and list(kept_recs[ki][:3]) == e:
                N = kept_recs[ki][3]
                assert has3 and N % 48 == 0, (r, e, N)
                cert = certify(r, e, N)
                assert cert is not None and cert[0], (r, e, N, cert)
                ratio = cert[1] / hasse(r)[2]
                lcm_ratio_min = ratio if lcm_ratio_min is None else min(lcm_ratio_min, ratio)
                points_hist[cert[2]] = points_hist.get(cert[2], 0) + 1
                orders.append(N)
                facs.append(factorize(N))
                ki += 1
                kept += 1
                stat[cls][1] += 1
                stat[cls][2] += 1
            elif has3:
                stat[cls][1] += 1
                assert ri < len(rejected), (r, e)
                N = rejected[ri]
                ri += 1
                if certify_v2_is_3(r, e, N):
                    fast_cert += qs_big(r, N)
                else:
                    assert False, (r, e, N)
                rejected_v2 += 1
        assert ki == N_PER
    assert ri == len(rejected)
    assert kept == 8000 and all(N % 48 == 0 for N in orders)

    # smoothness by factorization, cross-checked on every decision by trial division plus gcd
    k48, cross = {u: 0 for u in US}, 0
    for u in US:
        for pidx, r in enumerate(primes):
            B = smooth_bound(r, u)
            for i in range(N_PER):
                j = pidx * N_PER + i
                sm = max(facs[j]) <= B
                assert sm == is_smooth_cross(orders[j], B, SMALL_PRIMES), (u, r, orders[j], B)
                cross += 1
                k48[u] += sm

    # reference: B-smooth multiples of 48 in the Hasse interval
    ref = {}
    for u in US:
        ds = [p_div_density(r, smooth_bound(r, u), SMALL_PRIMES) for r in primes]
        P48 = sum(d[0] for d in ds) / 40
        ref[u] = {"P48": round(P48, 6), "predicted": round(8000 * P48, 1),
                  "count": sum(d[1] for d in ds), "multiples_of_48": sum(d[2] for d in ds)}

    # cofactor model: strip the exact 13-smooth part, cofactor treated as a random 13-rough integer
    cof = []
    for N in orders:
        for q in (2, 3, 5, 7, 11, 13):
            while N % q == 0:
                N //= q
        cof.append(N)
    Bs_all = sorted(set(smooth_bound(r, u) for r in primes for u in US))
    grid = DensityGrid()
    dens = grid.densities(cof, Bs_all)
    model = {}
    for u in US:
        ps = [dens[i][smooth_bound(primes[i // N_PER], u)] for i in range(8000)]
        C, var = sum(ps), sum(p * (1 - p) for p in ps)
        model[u] = {"k48": k48[u], "C": round(C, 2), "var": round(var, 2),
                    "z": round((k48[u] - C) / math.sqrt(var), 4),
                    "gain_vs_random": round(k48[u] / RANDOM_K[u], 4),
                    "gain_vs_k24": round(k48[u] / K24[u], 4),
                    "obs_over_P48": round(k48[u] / ref[u]["predicted"], 4)}
    clause_z = all(abs(model[u]["z"]) <= 2 for u in US)
    clause_gain = k48[3.0] / RANDOM_K[3.0] >= 2.6
    clause_monotone = all(k48[u] >= K24[u] for u in US)
    refutes = any(model[u]["z"] <= -3 for u in US)
    verdict = "supports" if (clause_z and clause_gain and clause_monotone) else ("refutes" if refutes else "inconclusive")
    out = {
        "ok": True, "task": "T-4550", "no_sub_sqrt_claim": True,
        "primes": 40, "primes_r1mod3": sum(1 for r in primes if r % 3 == 1), "primes_r2mod3": sum(1 for r in primes if r % 3 == 2),
        "curves": kept, "certified_orders": kept, "min_lcm_over_hasse_length": round(lcm_ratio_min, 3),
        "certificate_points_histogram": {str(k): v for k, v in sorted(points_hist.items())},
        "tried": tried, "halving_eligible": eligible, "halving_rate": round(eligible / tried, 4),
        "with_3": sum(v[1] for v in stat.values()),
        "rejected_3_not_dividing": eligible - kept - rejected_v2,
        "rejected_16_not_dividing": rejected_v2, "rejected_16_fast_certificate": fast_cert,
        "kept_by_class": {str(k): v[2] for k, v in stat.items()},
        "with3_by_class": {str(k): v[1] for k, v in stat.items()},
        "eligible_by_class": {str(k): v[0] for k, v in stat.items()},
        "selection_rate_r1mod3": round(stat[1][2] / stat[1][0], 4),
        "selection_rate_r2mod3": round(stat[2][2] / stat[2][0], 4),
        "given_3_rate_16_divides": round(kept / sum(v[1] for v in stat.values()), 4),
        "k48_24bit": {str(u): sum(max(facs[j]) <= smooth_bound(primes[j // N_PER], u) for j in range(20 * N_PER)) for u in US},
        "k48_28bit": {str(u): sum(max(facs[j]) <= smooth_bound(primes[j // N_PER], u) for j in range(20 * N_PER, 40 * N_PER)) for u in US},
        "smoothness_cross_checks": cross,
        "reference": {str(u): v for u, v in ref.items()}, "model": {str(u): v for u, v in model.items()},
        "clause_z": clause_z, "clause_gain_2_6": clause_gain, "clause_monotone_over_24": clause_monotone,
        "verdict": verdict, "grid_sieves": grid.sieves, "verify_s": round(time.time() - t0, 2),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
