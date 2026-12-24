#!/usr/bin/env python3
"""
synthesis_audit.py

Independent, deterministic, pure-stdlib arithmetic audit for the T-0001
synthesis update covering verified waves R972-R982 (and the verified R982.S1
order-norm component).

This script does NOT execute or copy untrusted code. It re-derives from scratch
small finite instances of the algebraic and combinatorial statements reported
in the corpus. It is a finite numerical audit only; the general theorems are
established by the cited Lean 4 kernel checks, not by this script.

Final stdout line: ECDLP_RESULT_JSON: {...}
"""

import json
from fractions import Fraction
from math import isqrt


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def ceil_sqrt(n):
    u = isqrt(n)
    return u if u * u == n else u + 1


def ceil_sqrt_half(r):
    # least u with r <= 2*u^2
    u = 1
    while 2 * u * u < r:
        u += 1
    return u


class Audit:
    def __init__(self):
        self.violations = 0
        self.counts = {}

    def check(self, cond, label):
        if not cond:
            self.violations += 1
            if self.violations <= 20:
                print("VIOLATION:", label)
        return cond

    def add(self, name, n):
        self.counts[name] = self.counts.get(name, 0) + n


# ---------------------------------------------------------------------------
# R972: Schnorr special-soundness / ECDSA nonce-reuse extraction
# ---------------------------------------------------------------------------
def audit_r972(a):
    checks = 0
    for r in primes_upto(67):
        for d in range(1, r):
            for k in [1, 2, (r // 3) or 1, r - 1]:
                # Schnorr transcripts with same commitment R=[k]P
                e1 = 1
                for e2 in range(2, min(r, 8)):
                    s1 = (k + e1 * d) % r
                    s2 = (k + e2 * d) % r
                    if (e1 - e2) % r == 0:
                        continue
                    d_hat = ((s1 - s2) * pow((e1 - e2) % r, -1, r)) % r
                    a.check(d_hat == d, "R972 Schnorr extraction")
                    checks += 1
        # ECDSA nonce reuse: same k and same x-coordinate rx of R=[k]P,
        # two different hashes h1,h2.
        rx = 1 if r == 2 else 2
        for k in [1, 2, (r // 3) or 1]:
            if k % r == 0:
                continue
            for d in [1, (r - 1) if r > 2 else 1]:
                h1, h2 = 1 % r, 2 % r
                if (h1 - h2) % r == 0:
                    continue
                s1 = (pow(k % r, -1, r) * (h1 + rx * d)) % r
                s2 = (pow(k % r, -1, r) * (h2 + rx * d)) % r
                if (s1 - s2) % r == 0:
                    continue
                k_hat = ((h1 - h2) * pow((s1 - s2) % r, -1, r)) % r
                a.check(k_hat == k % r, "R972 ECDSA nonce recovery")
                d_hat = ((s1 * k_hat - h1) * pow(rx, -1, r)) % r
                a.check(d_hat == d % r, "R972 ECDSA key recovery")
                checks += 1
    a.add("r972_transcripts", checks)


# ---------------------------------------------------------------------------
# R973 / R974: Kangaroo and BSGS identities and coverage bounds
# ---------------------------------------------------------------------------
def audit_r973_r974(a):
    n_id = 0
    for W in range(1, 120):
        for m in range(1, 30):
            lhs = (W + 2 * m * m) ** 2
            rhs_id = (W - 2 * m * m) ** 2
            a.check(lhs - 8 * m * m * W == rhs_id, "R973 AM-GM identity")
            a.check(8 * m * m * W <= lhs, "R973 AM-GM bound")
            n_id += 1
    a.add("r973_amgm_cases", n_id)

    n_cov = 0
    n_unq = 0
    n_batch = 0
    for r in primes_upto(97):
        for M in range(1, r + 1):
            L = (r + M - 1) // M
            # coverage: every k < r has a decomposition k = j + i*M
            seen = {}
            for i in range(L):
                for j in range(M):
                    k = j + i * M
                    if k < r:
                        seen.setdefault(k, []).append((i, j))
            a.check(len(seen) == r, "R974 BSGS coverage")
            for k in range(r):
                a.check(k in seen, "R974 BSGS k present")
            n_cov += r
            # AM-GM barrier 4r <= (M+L)^2
            a.check(4 * r <= (M + L) ** 2, "R974 BSGS AM-GM")
            # uniqueness when M*L <= r
            if M * L <= r:
                for k, reps in seen.items():
                    a.check(len(reps) == 1, "R974 BSGS uniqueness")
                    n_unq += 1
            # batch bound: r <= M*L implies 4*N*r <= (M + N*L)^2
            for N in [0, 1, 2, 3, 7]:
                a.check(4 * N * r <= (M + N * L) ** 2, "R974 batch bound")
                n_batch += 1
        # memory barrier: with table B, giant steps L >= r/B
        for B in range(1, r + 1):
            L = (r + B - 1) // B
            a.check(B * L >= r and L >= Fraction(r, B), "R974 memory barrier")
    a.add("r974_bsgs_covered_keys", n_cov)
    a.add("r974_bsgs_unique_keys", n_unq)
    a.add("r974_batch_cases", n_batch)


# ---------------------------------------------------------------------------
# R976: MOV / Frey-Ruck cyclotomic divisibility
# ---------------------------------------------------------------------------
def phi_k(p, k):
    if k == 2:
        return p + 1
    if k == 3:
        return p * p + p + 1
    if k == 4:
        return p * p + 1
    if k == 6:
        return p * p - p + 1
    if k == 12:
        return p ** 4 - p ** 2 + 1
    raise ValueError(k)


def audit_r976(a):
    n = 0
    ps = primes_upto(200)
    for p in ps:
        for k in [3, 4, 6, 12]:
            val = phi_k(p, k)
            for r in ps:
                if val % r == 0:
                    a.check(pow(p, k, r) == 1, "R976 Phi_k divisibility")
                    n += 1
    # supersingular k=2: p = 3 mod 4, r | p+1, r > 2, r prime
    n2 = 0
    for p in [x for x in ps if x % 4 == 3]:
        for r in ps:
            if r > 2 and (p + 1) % r == 0:
                a.check((p * p - 1) % r == 0, "R976 k=2 p^2=1")
                a.check((p - 1) % r != 0, "R976 k=2 exact degree")
                n2 += 1
    a.add("r976_phi_cases", n)
    a.add("r976_supersingular_k2_cases", n2)


# ---------------------------------------------------------------------------
# R977: HNP congruence, bijection, Minkowski threshold, Kannan norm bound
# ---------------------------------------------------------------------------
def audit_r977(a):
    n = 0
    for r in primes_upto(43):
        for s in range(1, r):
            s_inv = pow(s, -1, r)
            for R in range(1, r):
                for h in [0, 1, (r // 2) or 1]:
                    vals = [((s_inv * (h + R * d)) % r) for d in range(r)]
                    a.check(len(set(vals)) == r, "R977 unbiased bijection")
                    n += r
    # Minkowski threshold r*B^m < r^m when B^m < r^(m-1)
    for r in primes_upto(31):
        for m in range(1, 5):
            for B in range(1, 8):
                if B ** m < r ** (m - 1):
                    a.check(r * B ** m < r ** m, "R977 Minkowski")
                    n += 1
    # Kannan norm bound for small m,B and admissible coordinates
    for m in range(1, 6):
        for B in range(1, 6):
            for ki in [0, 1, B, -B]:
                for wd in [0, 1, B]:
                    sq = sum(x * x for x in [ki] * m) + wd * wd + B * B
                    a.check(sq <= (m + 2) * B * B, "R977 Kannan norm bound")
                    n += 1
    a.add("r977_cases", n)


# ---------------------------------------------------------------------------
# R978: ROS sub-threshold pigeonhole barrier and binary coverage threshold
# ---------------------------------------------------------------------------
def audit_r978(a):
    n = 0
    for ell in range(1, 6):
        for r in primes_upto(41):
            if (1 << ell) < r:
                a.check((1 << ell) < r, "R978 subthreshold cardinality")
                # no map from 2^ell bit strings can cover r residues
                a.check(len(set(range(1 << ell))) < r, "R978 non-surjective")
                n += 1
            elif (1 << ell) >= r:
                # canonical integer encoding covers every residue mod r
                image = set(x % r for x in range(1 << ell))
                a.check(len(image) == r, "R978 at/above threshold coverage")
                n += r
    a.add("r978_cases", n)


# ---------------------------------------------------------------------------
# R979 / R980: Cheon d=2 collision characterization, completeness, candidates
# ---------------------------------------------------------------------------
def audit_r979_r980(a):
    n = 0
    for r in primes_upto(61):
        # one-branch completeness, u = ceil(sqrt r)
        u = ceil_sqrt(r)
        for alpha in range(r):
            i = alpha // u
            j = alpha % u
            a.check(i < u and j < u, "R979 one-branch ranges")
            a.check(j + i * u == alpha, "R979 one-branch split")
            B = (alpha - j) ** 2 % r
            C = (i * u) ** 2 % r
            a.check(B == C, "R979 one-branch collision")
            n += 1

        # two-branch completeness, u = ceil(sqrt(r/2))
        u2 = ceil_sqrt_half(r)
        a.check(r <= 2 * u2 * u2, "R979 two-branch u spec")
        for alpha in range(r):
            if alpha < u2 * u2:
                i = alpha // u2
                j = alpha % u2
                rep = (j + i * u2) % r
            else:
                m = r - alpha
                i = (m - 1) // u2 + 1
                j = u2 - 1 - (m - 1) % u2
                rep = (j - i * u2) % r
            a.check(rep == alpha, "R979 two-branch representation")
            a.check(((alpha - j) ** 2 - (i * u2) ** 2) % r == 0,
                    "R979 two-branch collision")
            cands = {(j + i * u2) % r, (j - i * u2) % r}
            a.check(alpha in cands, "R979 candidate recovery")
            a.check(len(cands - {alpha}) <= 1, "R979 at most one false sign")
            n += 1

        # exhaustive collision characterization on small primes
        if r <= 23:
            u3 = ceil_sqrt(r)
            for alpha in range(r):
                for j in range(u3):
                    B = (alpha - j) ** 2 % r
                    for i in range(u3 + 1):
                        C = (i * u3) ** 2 % r
                        prod = ((alpha - j - i * u3) *
                                (alpha - j + i * u3)) % r
                        a.check((B == C) == (prod == 0),
                                "R979 collision iff product zero")
                        n += 1

        # d = d1 + d2*m decomposition and 2m+1 cost arithmetic
        for m in range(1, 10):
            for d in range(1, m * m):
                d1, d2 = d % m, d // m
                a.check(d1 < m and d2 < m and d1 + d2 * m == d,
                        "R980 base-m decomposition")
                a.check(m + (m + 1) == 2 * m + 1, "R980 cost")
                n += 1

        # auxiliary uniqueness d*A = 1 iff A = d^{-1}
        for d in range(1, r):
            inv = pow(d, -1, r)
            sols = [A for A in range(r) if (d * A - 1) % r == 0]
            a.check(sols == [inv], "R980 auxiliary uniqueness")
            n += 1
    a.add("r979_r980_cases", n)


# ---------------------------------------------------------------------------
# R981: Bellare-Neven forking variance, splitting, tightness
# ---------------------------------------------------------------------------
def audit_r981(a):
    n = 0
    # Profile checks over deterministic arrays
    profiles = []
    for N in [1, 2, 3, 5, 8, 12]:
        profiles.append([0] * N)
        profiles.append([3] * N)
        profiles.append(list(range(N)))
        profiles.append([(x * x + 1) % 4 for x in range(N)])
        profiles.append([1 if x % 3 == 0 else 0 for x in range(N)])
    for arr in profiles:
        N = len(arr)
        tot = sum(arr)
        fork = sum(x * (x - 1) for x in arr)
        sumsq = sum(x * x for x in arr)
        rhs = sum((arr[x] - arr[y]) ** 2 for x in range(N) for y in range(N))
        a.check(2 * (N * sumsq - tot * tot) == rhs, "R981 variance identity")
        a.check(tot * tot <= N * (fork + tot), "R981 splitting bound")
        constant = len(set(arr)) == 1
        a.check((tot * tot == N * (fork + tot)) == constant,
                "R981 equality iff constant")
        for h in [1, 2, 5]:
            acc = Fraction(tot, N * h)
            frk = Fraction(fork, N * h * h)
            a.check(frk >= acc * (acc - Fraction(1, h)), "R981 rational bound")
            n += 1

    # Fork-triple cardinality on small Boolean tables
    from itertools import product
    for N, h in [(2, 3), (3, 3), (2, 4)]:
        for bits in product([False, True], repeat=N * h):
            A = [bits[x * h:(x + 1) * h] for x in range(N)]
            counts = [sum(row) for row in A]
            fork = sum(c * (c - 1) for c in counts)
            triples = sum(1 for x in range(N) for c1 in range(h)
                          for c2 in range(h)
                          if A[x][c1] and A[x][c2] and c1 != c2)
            a.check(fork == triples, "R981 fork triple cardinality")
            n += 1

    # H3 uniform attainment, exact gap, strict inequality, and general
    # variance-difference identity for deterministic q-slot profiles
    for q in [1, 2, 3, 4, 8]:
        for M in [1, 2, 4]:
            for h in [2, 4, 8]:
                for c in [0, 1, 2]:
                    # uniform profile: a[i][x] = c
                    acc = Fraction(q * M * c, M * h)
                    frk = Fraction(q * M * c * (c - 1), M * h * h)
                    a.check(frk == acc * (acc / q - Fraction(1, h)),
                            "R981 H3 attainment")
                    if q >= 2 and c >= 1:
                        gap = acc * (acc - Fraction(1, h)) - frk
                        a.check(gap == acc * acc * (1 - Fraction(1, q)),
                                "R981 H3 exact gap")
                        a.check(frk < acc * (acc - Fraction(1, h)),
                                "R981 H3 strict")
                    n += 1
                # deterministic skewed profile
                for q in [1, 2, 4]:
                    arr = [[((i + 1) * (x + 1)) % 3 for x in range(M)]
                           for i in range(q)]
                    S = sum(sum(row) for row in arr)
                    F = sum(v * (v - 1) for row in arr for v in row)
                    sumsq = sum(v * v for row in arr for v in row)
                    acc = Fraction(S, M * h)
                    frk = Fraction(F, M * h * h)
                    V = q * M * sumsq - S * S
                    diff = frk - acc * (acc / q - Fraction(1, h))
                    a.check(diff == Fraction(V, q * M * M * h * h),
                            "R981 H3 variance difference")
                    if V >= 0:
                        a.check(frk >= acc * (acc / q - Fraction(1, h)),
                                "R981 H3 general bound")
                    n += 1
    a.add("r981_cases", n)


# ---------------------------------------------------------------------------
# R982.S1: imaginary quadratic order norm identity and degree barrier
# ---------------------------------------------------------------------------
def audit_r982_order_norm(a):
    n = 0
    mult = 0
    for k in range(-40, 0):
        for tau in [0, 1]:
            Delta = 4 * k + tau
            # |Delta|/4 ceiling = -k
            check_ceil = -((-Delta) // 4) if False else None
            # ceil(|Delta|/4) with integer arithmetic
            absD = -Delta
            ceil_abs = (absD + 3) // 4
            a.check(ceil_abs == -k, "R982 ceil identity")
            minimizers = set()
            for aa in range(-15, 16):
                for bb in range(-15, 16):
                    if bb == 0:
                        continue
                    N = aa * aa + tau * aa * bb + (-k) * bb * bb
                    a.check(4 * N == (2 * aa + tau * bb) ** 2 +
                            bb * bb * (-Delta), "R982 norm identity")
                    a.check(4 * N >= -Delta, "R982 non-scalar lower bound")
                    a.check(N >= ceil_abs, "R982 ceiling lower bound")
                    if N == ceil_abs:
                        minimizers.add((aa, bb))
                    n += 1
            expected = {(0, 1), (0, -1)}
            if tau == 1:
                expected |= {(-1, 1), (1, -1)}
            # in the box all true minimizers are contained; check inclusion
            a.check(minimizers == expected, "R982 minimizer classification")
            # barrier |Delta| > 4B -> N > B
            for B in range(0, 40):
                if absD > 4 * B:
                    for aa in range(-8, 9):
                        for bb in range(-8, 9):
                            if bb == 0:
                                continue
                            N = aa * aa + tau * aa * bb + (-k) * bb * bb
                            a.check(N > B, "R982 degree barrier")
                            n += 1
    # multiplicativity: omega^2 = tau*omega + k
    for k in range(-10, 0):
        for tau in [0, 1]:
            def norm(x, y):
                return x * x + tau * x * y + (-k) * y * y
            for a1 in range(-3, 4):
                for b1 in range(-3, 4):
                    for a2 in range(-3, 4):
                        for b2 in range(-3, 4):
                            da = a1 * a2 + k * b1 * b2
                            db = a1 * b2 + a2 * b1 + tau * b1 * b2
                            a.check(norm(da, db) == norm(a1, b1) * norm(a2, b2),
                                    "R982 norm multiplicativity")
                            n += 1
                            mult += 1
    a.add("r982_order_norm_cases", n)
    a.add("r982_multiplicativity_cases", mult)


def main():
    a = Audit()
    audit_r972(a)
    audit_r973_r974(a)
    audit_r976(a)
    audit_r977(a)
    audit_r978(a)
    audit_r979_r980(a)
    audit_r981(a)
    audit_r982_order_norm(a)
    result = {
        "ok": a.violations == 0,
        "violations": a.violations,
        "components": sorted(k for k in a.counts if k.startswith("r")),
        "counts": a.counts,
        "note": "Finite independent arithmetic audit only; general theorems are the cited Lean 4 kernel checks.",
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
