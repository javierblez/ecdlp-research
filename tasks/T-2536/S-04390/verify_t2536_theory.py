#!/usr/bin/env python3
"""T-2536 synthesis verifier (pure stdlib, deterministic seeds).

Question of T-2536: do certified Sidon step sets S of Z/rZ lower the second-largest
eigenvalue modulus of the m-step uniform walk, max_{k != 0} |lambda_k| with
lambda_k = (1/m) sum_{a in S} exp(2 pi i k a / r), relative to uniform random m-sets?
The pre-registered grid is already verified three times as inconclusive; this script
does not repeat it. It computes the facts that explain the outcome and bound it:

  I.   exact spectral moment identities on every constructed set,
  II.  flat Singer difference-set cells against their random baselines,
  III. uniformly rejection-sampled generic Sidon sets (m = 8, 16) against random,
  IV.  a clustered certified 32-mark Sidon set with a near-zero gap, and the
       acceptance probability of unbiased 32-mark sampling,
  V.   the exact binomial tail of the hypothesis statement on the verified 25/64 count.
"""
import itertools
import json
import math
import random
import sys
import time
from fractions import Fraction

MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
GENERIC = ((1031, 8), (4093, 8), (8209, 8), (4093, 16), (8209, 16), (16363, 16))
N_RANDOM = 100
N_SIDON = 30


def is_prime(n):
    if n < 2:
        return False
    for p in MR:
        if n % p == 0:
            return n == p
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


def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def tables(r):
    w = 2.0 * math.pi / r
    return [complex(math.cos(w * j), math.sin(w * j)) for j in range(r)]


def spectrum(r, s, tab):
    """Return (max, min, sum2, sum4) of |lambda_k|^2 and its powers over k != 0."""
    m = len(s)
    inv2 = 1.0 / (m * m)
    mx, mn, s2, s4 = 0.0, 1e9, 0.0, 0.0
    for k in range(1, (r - 1) // 2 + 1):      # |lambda_k| = |lambda_{r-k}|
        acc = 0j
        for a in s:
            acc += tab[(k * a) % r]
        v = (acc.real * acc.real + acc.imag * acc.imag) * inv2
        mx = max(mx, v)
        mn = min(mn, v)
        s2 += 2.0 * v
        s4 += 2.0 * v * v
    return mx, mn, s2, s4


def diff_counts(r, s):
    n = {}
    for a in s:
        for b in s:
            d = (a - b) % r
            n[d] = n.get(d, 0) + 1
    return n


def is_sidon(r, s):
    n = diff_counts(r, s)
    return all(v == 1 for d, v in n.items() if d != 0)


def exact_moments(r, s):
    """Exact second and fourth spectral moments over k != 0 as Fractions."""
    m = len(s)
    n = diff_counts(r, s)
    return Fraction(r - m, m), Fraction(r * sum(v * v for v in n.values()), m ** 4) - 1


def flat_fourth(r, m):
    """Cauchy-Schwarz lower bound on the fourth moment; attained by a flat spectrum."""
    return Fraction((r - m) ** 2, m * m * (r - 1))


def gf_pow(x, e, mul, one):
    y = one
    while e:
        if e & 1:
            y = mul(y, x)
        x = mul(x, x)
        e >>= 1
    return y


def singer(q):
    """Singer difference set {i in Z/(q^2+q+1) : Tr(g^i) = 0}, g primitive in GF(q^3)."""
    r = q * q + q + 1
    c0 = c1 = None
    for c1c in range(q):
        for c0c in range(1, q):
            if all((x ** 3 + c1c * x + c0c) % q for x in range(q)):
                c0, c1 = c0c, c1c
                break
        if c0 is not None:
            break
    assert c0 is not None

    def mul(a, b):
        p0, p1, p2 = a
        q0, q1, q2 = b
        r0 = p0 * q0
        r1 = p0 * q1 + p1 * q0
        r2 = p0 * q2 + p1 * q1 + p2 * q0
        r3 = p1 * q2 + p2 * q1
        r4 = p2 * q2
        return ((r0 - c0 * r3) % q, (r1 - c1 * r3 - c0 * r4) % q, (r2 - c1 * r4) % q)

    def trace(a):
        return (3 * a[0] - 2 * c1 * a[2]) % q

    one = (1, 0, 0)
    order = q ** 3 - 1
    fac = prime_factors(order)
    g = next(cand for cand in itertools.product(range(q), repeat=3) if cand != (0, 0, 0)
             and all(gf_pow(cand, order // f, mul, one) != one for f in fac))
    dset, x = [], one
    for i in range(r):
        if trace(x) == 0:
            dset.append(i)
        x = mul(x, g)
    assert len(dset) == q + 1
    n = diff_counts(r, dset)
    assert all(v == 1 for dd, v in n.items() if dd != 0), "not a perfect difference set"
    return r, dset


def bose_chowla(q):
    """Bose-Chowla Sidon set of size q in Z/(q^2-1), as integers in [0, q^2-1)."""
    squares = {(x * x) % q for x in range(1, q)}
    d = next(v for v in range(2, q) if v not in squares)
    order = q * q - 1
    fac = prime_factors(order)
    one = (1, 0)

    def mul(a, b):
        return ((a[0] * b[0] + d * a[1] * b[1]) % q, (a[0] * b[1] + a[1] * b[0]) % q)

    g = next(cand for cand in itertools.product(range(q), repeat=2) if cand != (0, 0)
             and all(gf_pow(cand, order // f, mul, one) != one for f in fac))
    alpha = gf_pow(g, q - 1, mul, one)
    marks, x = [], one
    for a in range(order):
        if x[1] == alpha[1]:            # theta^a - alpha lies in GF(q)
            marks.append(a)
        x = mul(x, g)
    assert len(marks) == q, "Bose-Chowla set has wrong size"
    assert is_sidon(order, marks), "Bose-Chowla set is not Sidon"
    return marks


def random_sidon(r, m, n, rng):
    """Uniform m-subsets kept iff Sidon: unbiased sampling, with the trial count."""
    out, trials = [], 0
    while len(out) < n:
        trials += 1
        s = rng.sample(range(r), m)
        if is_sidon(r, s):
            out.append(s)
    return out, trials


def log_accept(m, r):
    """Heuristic log acceptance of unbiased sampling: the C(m,2) differences avoid 2i residues."""
    return sum(math.log(1.0 - 2.0 * i / (r - 1)) for i in range(m * (m - 1) // 2))


def binom_tail(n, p_num, p_den, k):
    """P(X <= k) for X ~ Binomial(n, p_num/p_den), exact."""
    p, q = Fraction(p_num, p_den), Fraction(p_den - p_num, p_den)
    tot = Fraction(0)
    for i in range(k + 1):
        tot += math.comb(n, i) * p ** i * q ** (n - i)
    return tot


def median(v):
    v = sorted(v)
    n = len(v)
    return v[n // 2] if n % 2 else 0.5 * (v[n // 2 - 1] + v[n // 2])


def main():
    t0 = time.perf_counter()
    checked = 0

    def moments_ok(r, s, sp):
        """Float spectral sums agree with the exact integer formulas."""
        nonlocal checked
        e2, e4 = exact_moments(r, s)
        ok = abs(sp[2] - float(e2)) < 1e-6 * float(e2) and abs(sp[3] - float(e4)) < 1e-6 * float(e4)
        assert ok, (r, len(s), sp[2], float(e2), sp[3], float(e4))
        checked += 1
        return e4

    # II. Singer cells: flat spectra.
    singer_cells = []
    for q in (5, 17, 41, 59, 83, 101, 113):
        r0 = q * q + q + 1
        if not is_prime(q) or not is_prime(r0) or r0 > 11000:
            continue
        r, ds = singer(q)
        tab = tables(r)
        sp = spectrum(r, ds, tab)
        e4 = moments_ok(r, ds, sp)
        assert e4 == flat_fourth(r, len(ds)), "Singer set is not flat in the fourth moment"
        rng = random.Random(20261221 + r)
        rand = [spectrum(r, rng.sample(range(r), len(ds)), tab)[0] for _ in range(N_RANDOM)]
        gap_flat = 1.0 - math.sqrt(sp[0])
        gap_rand = median(1.0 - math.sqrt(v) for v in rand)
        singer_cells.append({
            "q": q, "r": r, "m": len(ds), "flat_abs_dev": round(sp[0] - sp[1], 12),
            "gap_flat": round(gap_flat, 4), "gap_rand_med": round(gap_rand, 4),
            "ratio": round(gap_flat / gap_rand, 4),
            "l2_rand_med_over_log_r_over_m": round(median(rand) / (math.log(r) / len(ds)), 4),
        })

    # III. Generic Sidon sets, sampled without construction bias where that is feasible.
    generic = []
    for r, m in GENERIC:
        tab = tables(r)
        rng = random.Random(20261221 + 1000 * m + r)
        rs = [rng.sample(range(r), m) for _ in range(N_RANDOM)]
        sid, trials = random_sidon(r, m, N_SIDON, rng)
        spr = [spectrum(r, s, tab) for s in rs]
        sps = [spectrum(r, s, tab) for s in sid]
        f4r = [moments_ok(r, s, sp) for s, sp in zip(rs, spr)]
        f4s = [moments_ok(r, s, sp) for s, sp in zip(sid, sps)]
        for s in sid:
            assert is_sidon(r, s)
        sidon_formula = Fraction(r * (2 * m * m - m), m ** 4) - 1
        assert all(v == sidon_formula for v in f4s), "Sidon fourth moment is not set-independent"
        gr = [1.0 - math.sqrt(sp[0]) for sp in spr]
        gs = [1.0 - math.sqrt(sp[0]) for sp in sps]
        generic.append({
            "r": r, "m": m, "n_random": N_RANDOM, "n_sidon": N_SIDON, "trials": trials,
            "accept": round(N_SIDON / trials, 5), "accept_heuristic": round(math.exp(log_accept(m, r)), 5),
            "gap_rand_med": round(median(gr), 4), "gap_sidon_med": round(median(gs), 4),
            "ratio": round(median(gs) / median(gr), 4),
            "share_sidon_above_rand_med": round(sum(v > median(gr) for v in gs) / len(gs), 4),
            "share_gain_ge_10pct": round(sum(v >= 1.10 * median(gr) for v in gs) / len(gs), 4),
            "l2_rand_med": round(median(sp[0] for sp in spr), 4),
            "l2_rand_med_over_log_r_over_m": round(median(sp[0] for sp in spr) / (math.log(r) / m), 4),
            "fourth_rand_mean_over_flat": round(float(sum(f4r) / len(f4r) / flat_fourth(r, m)), 4),
            "fourth_sidon_over_flat": round(float(f4s[0] / flat_fourth(r, m)), 4),
        })

    # IV. Construction dependence at m = 32.
    marks = bose_chowla(37)
    clustered = sorted(marks)[:32]
    r = 8209
    assert is_sidon(r, clustered)
    tab = tables(r)
    sp = spectrum(r, clustered, tab)
    moments_ok(r, clustered, sp)
    rng = random.Random(20261221 + 1000 * 32 + r)
    rand32 = [spectrum(r, rng.sample(range(r), 32), tab)[0] for _ in range(N_RANDOM)]
    gap_rand32 = median(1.0 - math.sqrt(v) for v in rand32)
    gap_clustered = 1.0 - math.sqrt(sp[0])
    construction = {
        "r": r, "m": 32, "clustered_marks_span": clustered[-1] - clustered[0],
        "gap_clustered": round(gap_clustered, 4), "gap_rand_med": round(gap_rand32, 4),
        "ratio_clustered": round(gap_clustered / gap_rand32, 4),
        "log10_accept_m32_r1009": round(log_accept(32, 1009) / math.log(10.0), 1),
        "log10_accept_m32_r8209": round(log_accept(32, 8209) / math.log(10.0), 1),
    }

    # V. The hypothesis statement on the verified count.
    tail = binom_tail(64, 3, 4, 25)
    tail_lo = binom_tail(64, 3, 4, 33)        # adversarial fill of the 8 missing cells: 33/72
    out = {
        "ok": True, "task": "T-2536", "no_sub_sqrt_claim": True,
        "moment_checks": checked,
        "second_moment_law": "sum_{k!=0} |lambda_k|^2 = (r-m)/m for every m-set",
        "sidon_fourth_law": "sum_{k!=0} |lambda_k|^4 = r(2m^2-m)/m^4 - 1 for every Sidon set",
        "singer_cells": singer_cells,
        "singer_min_ratio": min(c["ratio"] for c in singer_cells),
        "generic_cells": generic,
        "generic_ratio_range": [min(c["ratio"] for c in generic), max(c["ratio"] for c in generic)],
        "construction": construction,
        "hyp_statement_binomial_p_le25_of64": float(tail),
        "hyp_statement_binomial_p_le33of72": float(tail_lo),
        "pre_registered_verdict": "inconclusive",
        "verify_s": round(time.perf_counter() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
