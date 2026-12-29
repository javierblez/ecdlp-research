#!/usr/bin/env python3
"""Deterministic census of small-trace prime-order curves E/F_p: y^2=x^3+a*x+b.

Exhaustive part (all primes 5<=p<=997): every nonsingular (a,b) pair is
counted exactly once in aggregate through isomorphism-orbit representatives.
The group F_p^* acts by (a,b)->(u^4 a, u^6 b), preserving #E.  For a!=0 we
take a-representatives modulo fourth powers and all b; each orbit meets this
slice in 2 points if p=1 (mod 4) and b!=0, else 1 point, giving exact weights
(p-1)/4, (p-1)/2, or (p-1)/gcd(4,p-1) for b=0.  For a=0 we take
b-representatives modulo sixth powers with weight (p-1)/gcd(6,p-1).
Point counts on a slice a=const for all b at once are the cyclic convolution
of the histogram of x^3+a*x with the Legendre symbol, evaluated by an FFT
(standard library only).  The orbit weighting is asserted against brute force
for all p<=31 inside this script.

Filter: r=#E=p+1-t prime, |t|<=3.  Embedding degree k=ord_r(p) (t=1 gives
the anomalous case r=p, reported separately).  Larger primes up to 2^20 are
sampled with a self-contained SplitMix64 RNG; a sampled curve is ruled out
for a candidate prime order r_t only by exhibiting a point P with
[r_t]P != O, and any survivor is certified by a naive O(p) recount.
Every reported example curve is independently recounted naively, r is proved
prime, and a non-identity point P with [r]P=O is exhibited.
BSGS discrete logs are run on certified prime-order instances and the exact
number of baby+giant steps is reported against sqrt(r).
"""
import json
import math
import time
from collections import Counter

START = time.monotonic()
TIME_CAP_S = 75.0


# ---------- basic number theory ----------
def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # deterministic Miller-Rabin bases for n < 3.3e24
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        y = pow(a, (p + 1) // 4, p)
        return y if y * y % p == a else None
    if legendre(a, p) != 1:
        return None
    # Tonelli-Shanks
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def embedding_degree(p, r):
    """ord_r(p); None in the anomalous case r=p."""
    if r == p:
        return None
    assert math.gcd(p, r) == 1
    phi = r - 1
    k = phi
    n = phi
    q = 2
    factors = []
    while q * q <= n:
        if n % q == 0:
            factors.append(q)
            while n % q == 0:
                n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        factors.append(n)
    for q in factors:
        while k % q == 0 and pow(p, k // q, r) == 1:
            k //= q
    assert pow(p, k, r) == 1
    return k


# ---------- FFT convolution ----------
def fft(a, invert):
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j |= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        ang = 2 * math.pi / length * (1 if invert else -1)
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length // 2
        for i in range(0, n, length):
            w = 1 + 0j
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * w
                a[i + k] = u + v
                a[i + k + half] = u - v
                w *= wlen
        length <<= 1
    if invert:
        for i in range(n):
            a[i] /= n
    return a


def convolution(a, b):
    n = 1
    while n < len(a) + len(b) - 1:
        n <<= 1
    fa = fft([complex(x, 0) for x in a] + [0j] * (n - len(a)), False)
    fb = fft([complex(x, 0) for x in b] + [0j] * (n - len(b)), False)
    for i in range(n):
        fa[i] *= fb[i]
    fft(fa, True)
    return [round(x.real) for x in fa[:len(a) + len(b) - 1]]


def slice_traces(p, a, chi):
    """Trace t(b) for every b, for fixed a.  #E=p+1+sum_x chi(x^3+ax+b)."""
    c = [0] * p
    for x in range(p):
        c[(x * x * x + a * x) % p] += 1
    e = [chi[(-i) % p] for i in range(p)]
    h = convolution(c, e)
    # cyclic g[b]=sum_v c[v] chi[v-b]; S(b)=sum_v c[v] chi[v+b]=g[-b]; t=-S
    g = [h[b] + (h[b + p] if b + p < len(h) else 0) for b in range(p)]
    return [-g[(-b) % p] for b in range(p)]


def chi_table(p):
    chi = [0] * p
    for x in range(1, p):
        chi[x * x % p] = 1
    for x in range(1, p):
        if chi[x] == 0:
            chi[x] = -1
    return chi


def census_prime(p):
    """Exact trace counts over all nonsingular (a,b), plus slice examples."""
    chi = chi_table(p)
    fourth = {pow(u, 4, p) for u in range(1, p)}
    reps, seen = [], set()
    for a in range(1, p):
        if a not in seen:
            reps.append(a)
            for f in fourth:
                seen.add(a * f % p)
    g4 = math.gcd(4, p - 1)
    assert len(reps) == g4
    counts = Counter()
    examples = {}  # t -> (a,b) first slice example with that trace
    for a in reps:
        traces = slice_traces(p, a, chi)
        for b in range(p):
            if (4 * a ** 3 + 27 * b * b) % p == 0:
                continue
            if b == 0:
                w = (p - 1) // g4
            elif p % 4 == 1:
                w = (p - 1) // 4
            else:
                w = (p - 1) // 2
            t = traces[b]
            counts[t] += w
            if abs(t) <= 3 and t not in examples:
                examples[t] = (a, b)
    sixth = {pow(u, 6, p) for u in range(1, p)}
    breps, seen = [], set()
    for b in range(1, p):
        if b not in seen:
            breps.append(b)
            for s in sixth:
                seen.add(b * s % p)
    g6 = math.gcd(6, p - 1)
    assert len(breps) == g6
    traces = slice_traces(p, 0, chi)
    for b in breps:
        t = traces[b]
        counts[t] += (p - 1) // g6
        if abs(t) <= 3 and t not in examples:
            examples[t] = (0, b)
    return counts, examples


def naive_order(p, a, b):
    chi = chi_table(p)
    return p + 1 + sum(chi[(x * x * x + a * x + b) % p] for x in range(p))


# ---------- elliptic curve arithmetic (affine, None = identity) ----------
def ec_add(p, a, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(p, a, n, P):
    R = None
    while n:
        if n & 1:
            R = ec_add(p, a, R, P)
        P = ec_add(p, a, P, P)
        n >>= 1
    return R


def find_point(p, a, b, x_start=0):
    for x in range(x_start, x_start + p):
        xx = x % p
        f = (xx * xx * xx + a * xx + b) % p
        y = sqrt_mod(f, p)
        if y is not None and y != 0:
            return (xx, y)
    return None


def certify(p, a, b, t):
    """Independent certification of a reported prime-order curve."""
    r = p + 1 - t
    assert (4 * a ** 3 + 27 * b * b) % p != 0
    assert is_prime(r), (p, a, b, r)
    assert naive_order(p, a, b) == r, (p, a, b, t)
    P = find_point(p, a, b)
    assert P is not None and ec_mul(p, a, r, P) is None
    disc = t * t - 4 * p
    return {
        "p": p, "a": a, "b": b, "t": t, "r": r,
        "k": embedding_degree(p, r),
        "frobenius_disc": disc,
        "disc_square_in_Fp": legendre(disc, p) >= 0,
        "certified_point": [P[0], P[1]],
    }


# ---------- deterministic RNG ----------
class SplitMix64:
    def __init__(self, seed):
        self.state = seed & ((1 << 64) - 1)

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n


def screen_candidate(p, a, b, r, rng, max_points=6):
    """True if [r]P=O for several points (then caller must recount naively);
    False is a proof that #E != r, via an exhibited point with [r]P != O."""
    for _ in range(max_points):
        P = find_point(p, a, b, rng.below(p))
        if P is None:
            return True
        if ec_mul(p, a, r, P) is not None:
            return False
    return True


def bsgs(p, a, b, r):
    P = find_point(p, a, b)
    n_secret = (r // 2) + 12345 % max(1, r // 3)
    Q = ec_mul(p, a, n_secret, P)
    m = math.isqrt(r) + 1
    baby = {}
    cur = None
    work = 0
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(p, a, cur, P)
        work += 1
    factor = ec_mul(p, a, m, P)
    neg_factor = (factor[0], (-factor[1]) % p)
    cur = Q
    found = None
    for i in range(m + 1):
        work += 1
        if cur in baby:
            found = (i * m + baby[cur]) % r
            break
        cur = ec_add(p, a, cur, neg_factor)
    assert found == n_secret, (p, r, found, n_secret)
    return {
        "p": p, "a": a, "b": b, "r": r, "n_recovered": found,
        "bsgs_work_steps": work,
        "sqrt_r": round(math.sqrt(r), 6),
        "work_over_sqrt_r": round(work / math.sqrt(r), 6),
    }


def main():
    # self-test: orbit-weighted census vs brute force for small p
    for p in primes_upto(31):
        if p <= 3:
            continue
        counts, _ = census_prime(p)
        chi = chi_table(p)
        brute = Counter()
        for a in range(p):
            for b in range(p):
                if (4 * a ** 3 + 27 * b * b) % p == 0:
                    continue
                brute[-sum(chi[(x * x * x + a * x + b) % p]
                           for x in range(p))] += 1
        assert counts == brute, p

    by_t = Counter()
    by_k = Counter()
    by_t_k = Counter()
    total_pairs = 0
    prime_order_pairs = 0
    k_violations = []
    examples_by_t = {}   # t -> list of (p,a,b), first per prime
    primes = [p for p in primes_upto(1000) if p > 3]
    for p in primes:
        counts, examples = census_prime(p)
        assert sum(counts.values()) == p * p - p  # p singular pairs
        assert all(abs(t) <= 2 * math.isqrt(p) + 1 for t in counts)
        total_pairs += p * p - p
        for t in (-3, -2, -1, 0, 1, 2, 3):
            r = p + 1 - t
            c = counts.get(t, 0)
            if c == 0 or not is_prime(r):
                continue
            by_t[t] += c
            prime_order_pairs += c
            k = embedding_degree(p, r)
            key = "anomalous_r_eq_p" if k is None else str(k)
            by_k[key] += c
            by_t_k["t=%d,k=%s" % (t, key)] += c
            if t in (-3, -1, 3) and k is not None and k < 3:
                if not (p == 5 and r == 3):
                    k_violations.append([p, t, r, k])
            if t in examples:
                examples_by_t.setdefault(t, []).append(
                    (p, examples[t][0], examples[t][1]))

    # reported examples: smallest-p and largest-p slice example per t
    reported = []
    for t in (-3, -1, 1, 3):
        lst = examples_by_t.get(t, [])
        chosen = []
        if lst:
            chosen.append(lst[0])
        if len(lst) > 1:
            chosen.append(lst[-1])
        for (p, a, b) in chosen:
            reported.append(certify(p, a, b, t))

    # seeded sampling at larger primes (all = 3 mod 4, up to 2^20)
    rng = SplitMix64(0xEC0117)
    sampling = []
    cap_triggered = False
    for p, n_sample in ((16363, 2000), (65519, 1000),
                        (262111, 500), (1048571, 250)):
        assert is_prime(p) and p <= 2 ** 20
        candidates = [(t, p + 1 - t) for t in (-3, -1, 1, 3)
                      if is_prime(p + 1 - t)]
        hits = []
        done = 0
        for _ in range(n_sample):
            if time.monotonic() - START > TIME_CAP_S:
                cap_triggered = True
                break
            a, b = rng.below(p), rng.below(p)
            if (4 * a ** 3 + 27 * b * b) % p == 0:
                continue
            done += 1
            for t, r in candidates:
                if screen_candidate(p, a, b, r, rng):
                    # survivor: certify or refute by naive recount
                    if naive_order(p, a, b) == r:
                        hits.append(certify(p, a, b, t))
                    break
        sampling.append({
            "p": p, "sampled_nonsingular": done,
            "candidate_t": [t for t, _ in candidates],
            "prime_order_small_trace_hits": hits,
        })

    # BSGS instances: one exhaustive-range curve, then searched larger ones
    bsgs_rows = []
    big = max((e for e in reported if e["t"] in (-3, -1, 3)),
              key=lambda e: e["r"])
    bsgs_rows.append(bsgs(big["p"], big["a"], big["b"], big["r"]))
    for p, t in ((16363, 3), (65519, -1)):
        r = p + 1 - t
        assert is_prime(r)
        found = None
        for _trial in range(200000):
            a, b = rng.below(p), rng.below(p)
            if (4 * a ** 3 + 27 * b * b) % p == 0:
                continue
            if screen_candidate(p, a, b, r, rng):
                if naive_order(p, a, b) == r:
                    found = (a, b)
                    break
        assert found is not None, p
        cert = certify(p, found[0], found[1], t)
        row = bsgs(p, found[0], found[1], r)
        row["t"] = t
        row["k"] = cert["k"]
        bsgs_rows.append(row)

    result = {
        "ok": True,
        "exhaustive_primes": [primes[0], primes[-1]],
        "exhaustive_prime_count": len(primes),
        "total_nonsingular_pairs": total_pairs,
        "prime_order_abs_t_le_3_pairs": prime_order_pairs,
        "counts_by_t": {str(t): by_t.get(t, 0) for t in (-3, -1, 1, 3)},
        "counts_by_k": dict(sorted(by_k.items(),
                                   key=lambda kv: (len(kv[0]), kv[0]))),
        "counts_by_t_k": dict(sorted(by_t_k.items())),
        "k_ge_3_violations_t_in_minus3_minus1_3": k_violations,
        "reported_examples_certified": reported,
        "sampling": sampling,
        "sampling_time_cap_triggered": cap_triggered,
        "bsgs": bsgs_rows,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
