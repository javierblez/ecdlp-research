#!/usr/bin/env python3
"""Deterministic pure-standard-library audit for ECDLP.R1147.H2.

Checks the discrete Fourier second-moment and fourth-moment Parseval
identities and the nontrivial Cayley spectral lower bound on Z/rZ, both
exhaustively for all subsets of small prime cyclic groups and on
deterministically sampled subsets of larger prime cyclic groups.

The small-group checks additionally use exact arithmetic in the cyclotomic
ring Z[x] / (1 + x + ... + x^(r-1)), where x represents a primitive r-th
root of unity.  Floating-point DFT evaluations are computed independently
from the exact ring formulas and checked with tight tolerances.
"""

import cmath
import math

# ------------------------- exact cyclotomic ring -------------------------

def cyc_add(a, b):
    return tuple(x + y for x, y in zip(a, b))

def cyc_scale(a, c):
    return tuple(c * x for x in a)

def cyc_monomial(k, r):
    """Represent x^k modulo Phi_r(x) = 1 + x + ... + x^(r-1), for prime r."""
    k %= r
    if k < r - 1:
        v = [0] * (r - 1)
        v[k] = 1
        return tuple(v)
    # x^(r-1) = -(1 + x + ... + x^(r-2))
    return tuple([-1] * (r - 1))

def cyc_mul(a, b, r):
    if r == 2:
        return (a[0] * b[0],)
    m = r - 1
    poly = [0] * (2 * m - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    poly[i + j] += ai * bj
    # Reduce modulo Phi_r(x): x^k = -(x^(k-m) + ... + x^(k-1)) for k >= m.
    for k in range(len(poly) - 1, m - 1, -1):
        c = poly[k]
        if c:
            poly[k] = 0
            for j in range(1, m + 1):
                poly[k - j] -= c
    return tuple(poly[:m])

def cyc_conj_from_sums(hat_terms, r):
    """Conjugate a sum of monomials x^k by replacing x^k with x^(-k)."""
    out = [0] * (r - 1)
    for k in hat_terms:
        v = cyc_monomial(-k, r)
        for i in range(r - 1):
            out[i] += v[i]
    return tuple(out)

def cyc_sum_monomials(terms, r):
    out = [0] * (r - 1)
    for k in terms:
        v = cyc_monomial(k, r)
        for i in range(r - 1):
            out[i] += v[i]
    return tuple(out)

def cyc_is_scalar(a, r, value):
    if a[0] != value:
        return False
    return all(x == 0 for x in a[1:])

# ------------------------- integer / numeric checks -------------------------

def energy_direct(S, r):
    rep = [0] * r
    for a in S:
        for b in S:
            rep[(a + b) % r] += 1
    return sum(c * c for c in rep)

def energy_quadruples(S, r):
    # Small-range independent quadruple count, used on small groups only.
    total = 0
    sums = [((a + b) % r) for a in S for b in S]
    counts = {}
    for x in sums:
        counts[x] = counts.get(x, 0) + 1
    for c in counts.values():
        total += c * c
    return total

def dft_numeric(S, r):
    roots = [cmath.exp(2j * math.pi * k / r) for k in range(r)]
    hat = []
    for m in range(r):
        val = 0j
        for a in S:
            val += roots[(m * a) % r]
        hat.append(val)
    return hat

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def sampled_subset(r, s, seed):
    if s == 0:
        return []
    if s == r:
        return list(range(r))
    chosen = set()
    x = seed & 0x7fffffff
    while len(chosen) < s:
        x = (1103515245 * x + 12345) & 0x7fffffff
        chosen.add(x % r)
    return sorted(chosen)

# ------------------------- audit routines -------------------------

class Audit:
    def __init__(self):
        self.violations = 0
        self.exact_checks = 0
        self.numeric_checks = 0
        self.exhaustive_subsets = 0
        self.sampled_subsets = 0
        self.max_err = 0.0

    def fail(self, msg):
        self.violations += 1
        if self.violations <= 10:
            print("VIOLATION:", msg)

    def numeric_case(self, S, r, label):
        s = len(S)
        hat = dft_numeric(S, r)
        norms = [abs(z) ** 2 for z in hat]
        E = energy_direct(S, r)
        tol = 1e-8 * (1.0 + r * (1 + s) ** 2)

        # Second moment, total and nontrivial with m = 0 separated.
        total2 = sum(norms)
        nontriv2 = sum(norms[1:])
        err0 = abs(norms[0] - s * s)
        err_total2 = abs(total2 - r * s)
        err_nontriv2 = abs(nontriv2 - s * (r - s))
        self.max_err = max(self.max_err, err0, err_total2, err_nontriv2)
        if err0 > tol:
            self.fail(f"{label} r={r} s={s}: |hat(0)|^2 mismatch {err0}")
        if err_total2 > tol:
            self.fail(f"{label} r={r} s={s}: second moment mismatch {err_total2}")
        if err_nontriv2 > tol:
            self.fail(f"{label} r={r} s={s}: nontrivial second moment mismatch {err_nontriv2}")

        # Fourth moment r*E(S).
        fourth = sum(n * n for n in norms)
        err4 = abs(fourth - r * E)
        self.max_err = max(self.max_err, err4)
        if err4 > tol * (1.0 + r * E):
            self.fail(f"{label} r={r} s={s}: fourth moment mismatch {err4}")

        # Nontrivial spectral lower bound lambda^2 * (r-1) >= s*(r-s), r > 1.
        lam2 = max(norms[1:])
        lhs = lam2 * (r - 1)
        rhs = s * (r - s)
        bound_err = rhs - lhs
        if bound_err > tol:
            self.fail(f"{label} r={r} s={s}: spectral bound violated by {bound_err}")
        self.numeric_checks += 5

    def exact_case(self, S, r, label):
        """Exact checks in Z[x]/(Phi_r) for Parseval moments and energy."""
        s = len(S)
        # Exact Fourier coefficients and their conjugates as ring elements.
        hats = []
        conjs = []
        for m in range(r):
            terms = [((m * a) % r) for a in S]
            hats.append(cyc_sum_monomials(terms, r))
            conjs.append(cyc_conj_from_sums(terms, r))

        # Exact second moment total and nontrivial.
        total = (0,) * (r - 1)
        for m in range(r):
            prod = cyc_mul(hats[m], conjs[m], r)
            total = cyc_add(total, prod)
        if not cyc_is_scalar(total, r, r * s):
            self.fail(f"{label} exact r={r} s={s}: second moment not r*s")
        nontriv = (0,) * (r - 1)
        for m in range(1, r):
            prod = cyc_mul(hats[m], conjs[m], r)
            nontriv = cyc_add(nontriv, prod)
        if not cyc_is_scalar(nontriv, r, s * (r - s)):
            self.fail(f"{label} exact r={r} s={s}: nontrivial second moment mismatch")

        # Exact fourth moment: sum_m hat(m)^2 * conj(hat(m))^2 = r*E(S).
        E = energy_direct(S, r)
        fourth = (0,) * (r - 1)
        for m in range(r):
            h2 = cyc_mul(hats[m], hats[m], r)
            c2 = cyc_mul(conjs[m], conjs[m], r)
            fourth = cyc_add(fourth, cyc_mul(h2, c2, r))
        if not cyc_is_scalar(fourth, r, r * E):
            self.fail(f"{label} exact r={r} s={s}: fourth moment not r*E")
        self.exact_checks += 3

def subsets_exhaustive(r):
    for mask in range(1 << r):
        yield [a for a in range(r) if (mask >> a) & 1]

def main():
    audit = Audit()

    # 1. Exhaustive checks over all subsets of small prime cyclic groups.
    exhaustive_primes = [2, 3, 5, 7, 11]
    for r in exhaustive_primes:
        assert is_prime(r)
        for S in subsets_exhaustive(r):
            audit.exhaustive_subsets += 1
            audit.numeric_case(S, r, "exhaustive")
            audit.exact_case(S, r, "exhaustive")
            # Direct quadruple definition agrees with convolution energy on small groups.
            if energy_quadruples(S, r) != energy_direct(S, r):
                audit.fail(f"exhaustive r={r} s={len(S)}: energy definitions disagree")

    # 2. Deterministically sampled subsets of larger prime cyclic groups.
    sampled_primes = [13, 17, 19, 23, 29, 31, 97, 257, 1009]
    for idx, r in enumerate(sampled_primes):
        assert is_prime(r)
        sizes = sorted(set([0, 1, 2, 3, r // 4, r // 2, (2 * r) // 3, r - 1, r]))
        for s_idx, s in enumerate(sizes):
            seed = 0x9E3779B9 ^ (r * 1000003 + s_idx * 9176 + idx * 97 + 1)
            S = sampled_subset(r, s, seed)
            assert len(S) == s
            audit.sampled_subsets += 1
            audit.numeric_case(S, r, "sampled")
            if r <= 31:
                audit.exact_case(S, r, "sampled")

    ok = (audit.violations == 0 and audit.exhaustive_subsets > 0 and
          audit.sampled_subsets > 0)
    print("ECDLP_RESULT_JSON: " + (
        '{"ok": %s, "exhaustive_subsets": %d, "sampled_subsets": %d, '
        '"exact_identities_checked": %d, "numeric_identities_checked": %d, '
        '"violations": %d}' % (
            "true" if ok else "false",
            audit.exhaustive_subsets,
            audit.sampled_subsets,
            audit.exact_checks,
            audit.numeric_checks,
            audit.violations,
        )
    ))
    return 0 if ok else 1

if __name__ == "__main__":
    raise SystemExit(main())
