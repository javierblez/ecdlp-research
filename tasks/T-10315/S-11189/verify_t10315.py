#!/usr/bin/env python3
"""
T-10315: Pure-Python census of Hasse-Witt invariants, sextic-twist
6th-power invariance, and formal-group 6-sparsity on pseudo-Mersenne j=0 curves.

All arithmetic is over F_p for E_b: y^2 = x^3 + b, with p = 2^k - c = 6m + 1.
The script is self-contained (Python standard library only), deterministic,
and runs the five required bit sizes k in {16,20,24,28,32}.

Method summary
--------------
* A j=0 curve E_b/F_p has CM by Z[omega], omega^2+omega+1=0.  Writing
  4p = L^2 + 27 M^2, the six sextic-twist traces are
      +/-L,  ±(L+9M)/2,  ±(L-9M)/2.
* The Hasse invariant of E_b is
      A_p(E_b) = C(3m,m) b^m mod p,
  and it is congruent to the trace t_b mod p.  For the base curve E_1 the
  value C = C(3m,m) mod p is obtained independently from the exact order of
  a point on E_1 (baby-step/giant-step order, then exact reduction), rather
  than by forming the enormous binomial integer.  For k <= 24 the binomial
  is also evaluated directly in O(m) modular operations and checked against
  the order-derived C.
* The six twist classes are represented by 1, g, ..., g^5 for a primitive
  root g of F_p^*.  The script checks A_p(E_{u b})^6 == A_p(E_b)^6 and
  that the six Hasse values are exactly the six CM traces.
* The formal group law for a=0 is w = z^3 + b w^3.  Its solution is
  6-sparse (only exponents 3 mod 6 through degree 32) and invariant under
  z -> beta z, where beta is a primitive cube root of unity mod p.
* Sample ECDLP instances are solved with a three-branch Pollard rho;
  the measured step counts are compared with the generic baseline
  sqrt(pi r / 2) and the order-6 baseline sqrt(pi r / 12) = generic / sqrt(6).
"""

import math
import random
import json
import sys
import time

# ---------------------------------------------------------------------------
# Basic modular arithmetic and primality
# ---------------------------------------------------------------------------

def is_prime(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (our n < 2^32)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else (-1 if v == p - 1 else 0)


def sqrt_mod(a, p):
    """Tonelli-Shanks square root modulo an odd prime p."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def add(P, Q, p):
    """Affine addition on y^2 = x^3 + b over F_p (b is implicit in the curve)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def mul(k, P, p):
    """Double-and-add scalar multiplication."""
    R = None
    while k > 0:
        if k & 1:
            R = add(R, P, p)
        P = add(P, P, p)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Baby-step/giant-step order and exact reduction
# ---------------------------------------------------------------------------

def bsgs_collision(P, p, N):
    """Return a positive n with n*P = O, n <= N, using BSGS."""
    m = math.isqrt(N) + 1
    table = {}
    Q = None
    for j in range(m):
        if Q not in table:
            table[Q] = j
        Q = add(Q, P, p)
    mp = mul(m, P, p)
    R = None
    for i in range(m + 1):
        if R in table:
            j = table[R]
            n = i * m - j
            if n > 0:
                return n
        R = add(R, mp, p)
    return None


def factor_int(n):
    """Trial-division factorization (n < 2^32)."""
    fs = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def exact_order(P, p, multiple):
    """Reduce a multiple of ord(P) to ord(P) by prime factors."""
    n = multiple
    for d in set(factor_int(n)):
        while n % d == 0 and mul(n // d, P, p) is None:
            n //= d
    return n


def point_order(P, p):
    """Exact order of P, using Hasse-bound BSGS."""
    if P is None:
        return 1
    N = p + 1 + 2 * math.isqrt(p) + 1
    mult = bsgs_collision(P, p, N)
    if mult is None:
        return None
    return exact_order(P, p, mult)


# ---------------------------------------------------------------------------
# j=0 CM traces and primitive roots
# ---------------------------------------------------------------------------

def rep_4p(p):
    """Return (L,M) with 4p = L^2 + 27 M^2 (first representation found)."""
    for M in range(0, math.isqrt(4 * p // 27) + 1):
        d = 4 * p - 27 * M * M
        if d < 0:
            break
        L = math.isqrt(d)
        if L * L == d:
            return L, M
    return None


def six_traces(p):
    """The six sextic-twist traces of j=0 curves over F_p."""
    rm = rep_4p(p)
    if rm is None:
        return None
    L, M = rm
    return sorted({L, -L, (L + 9 * M) // 2, -(L + 9 * M) // 2,
                   (L - 9 * M) // 2, -(L - 9 * M) // 2})


def factor_int_for_root(n):
    return factor_int(n)


def primitive_root(p):
    """A primitive root modulo the prime p."""
    fac = factor_int(p - 1)
    uniq = sorted(set(fac))
    for g in range(2, 100000):
        if all(pow(g, (p - 1) // q, p) != 1 for q in uniq):
            return g
    return None


def trace_from_A(A, p):
    """Integer trace t with |t| <= 2 sqrt(p) and t == A mod p."""
    bound = 2 * math.isqrt(p) + 2
    if A <= bound:
        return A
    if A >= p - bound:
        return A - p
    return None


# ---------------------------------------------------------------------------
# Pseudo-Mersenne primes with a prime-order sextic twist
# ---------------------------------------------------------------------------

def find_pseudo_po(k, cmax=200000):
    """Find p = 2^k - c, p == 1 mod 6, prime, with a prime twist order."""
    base = 1 << k
    for c in range(1, cmax + 1):
        p = base - c
        if p < 3:
            continue
        if p % 6 != 1:
            continue
        if not is_prime(p):
            continue
        st = six_traces(p)
        if st is None:
            continue
        if any(is_prime(p + 1 - t) for t in st):
            return p, c, st
    return None, None, None


# ---------------------------------------------------------------------------
# Identify #E_1 from a large-order point on E_1
# ---------------------------------------------------------------------------

def identify_E1(p, st, max_points=20):
    """
    Return (exponent, #E_1, points) using exact point orders.
    The six candidates p+1-t all lie in an interval of length 4 sqrt(p);
    an exponent > 4 sqrt(p) makes the divisible candidate unique.
    """
    cands = [p + 1 - t for t in st]
    threshold = 4 * math.isqrt(p)
    e = 1
    pts = []
    x = 2
    while len(pts) < max_points and x < 100000:
        rhs = (x * x % p * x + 1) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            P = (x, y)
            if P not in pts:
                n = point_order(P, p)
                if n is not None:
                    pts.append(P)
                    e = math.lcm(e, n)
                    if e > threshold:
                        div = [c for c in cands if c % e == 0]
                        if len(div) == 1:
                            return e, div[0], pts
        x += 1
    div = [c for c in cands if c % e == 0]
    return e, (div[0] if len(div) == 1 else None), pts


# ---------------------------------------------------------------------------
# Formal group w = z^3 + b w^3
# ---------------------------------------------------------------------------

def formal_series(b, p, deg=32):
    """Coefficients of w = z^3 + b w^3 truncated at degree deg."""
    w = {3: 1 % p}
    for _ in range(30):
        terms = list(w.items())
        w3 = {}
        nt = len(terms)
        for i in range(nt):
            e1, c1 = terms[i]
            for j in range(nt):
                e2, c2 = terms[j]
                for k in range(nt):
                    e3, c3 = terms[k]
                    e = e1 + e2 + e3
                    if e <= deg:
                        w3[e] = (w3.get(e, 0) + c1 * c2 * c3) % p
        nw = {3: 1 % p}
        for e, c in w3.items():
            if e <= deg:
                nw[e] = (nw.get(e, 0) + b * c) % p
        if nw == w:
            break
        w = nw
    return w


def check_formal(b, p, beta):
    """Check sparsity, first coefficients, and phi-invariance mod z^33."""
    w = formal_series(b, p, 32)
    bad = [e for e in w if e % 6 != 3]
    if bad:
        return False, w, bad
    if w.get(3, 0) != 1 % p:
        return False, w, bad
    if w.get(9, 0) != b % p:
        return False, w, bad
    if w.get(15, 0) != (3 * b * b) % p:
        return False, w, bad
    if w.get(21, 0) != (12 * b * b * b) % p:
        return False, w, bad
    wbeta = {}
    for e, c in w.items():
        wbeta[e] = (wbeta.get(e, 0) + c * pow(beta, e, p)) % p
    if wbeta != w:
        return False, w, bad
    return True, w, bad


# ---------------------------------------------------------------------------
# Pollard rho for the discrete logarithm
# ---------------------------------------------------------------------------

def rho_attempt(P, Q, r, p, seed, limit):
    """One three-branch Pollard-rho attempt; returns (n, steps) or (None, steps)."""
    rng = random.Random(seed)
    a1 = rng.randrange(1, r)
    a2 = rng.randrange(1, r)
    b1 = rng.randrange(1, r)
    j1 = mul(a1, P, p)
    j2 = mul(a2, P, p)
    j3 = mul(b1, Q, p)

    def step(x, y, R):
        if R is None:
            return (x + 1) % r, y, add(R, P, p)
        m = R[0] % 3
        if m == 0:
            return (x + a1) % r, y, add(R, j1, p)
        if m == 1:
            return (x + a2) % r, y, add(R, j2, p)
        return x, (y + b1) % r, add(R, j3, p)

    x = y = 0
    R = None
    tx, ty, tR = x, y, R
    hx, hy, hR = x, y, R
    steps = 0
    while steps < limit:
        tx, ty, tR = step(tx, ty, tR)
        steps += 1
        hx, hy, hR = step(hx, hy, hR)
        steps += 1
        hx, hy, hR = step(hx, hy, hR)
        steps += 1
        if tR == hR:
            if tR is None:
                return None, steps
            if ty != hy:
                num = (tx - hx) % r
                den = (hy - ty) % r
                if den == 0:
                    return None, steps
                n = num * pow(den, -1, r) % r
                if mul(n, P, p) == Q:
                    return n, steps
                return None, steps
            return None, steps
    return None, steps


def pollard_rho_solve(P, Q, r, p, seeds=range(12), per_attempt_limit=None):
    """Try rho seeds; return (n, steps) for the first successful seed."""
    if per_attempt_limit is None:
        per_attempt_limit = max(200000, 40 * math.isqrt(r) + 100000)
    total = 0
    for seed in seeds:
        rec, steps = rho_attempt(P, Q, r, p, seed, per_attempt_limit)
        total += steps
        if rec is not None:
            return rec, steps, seed
    return None, total, None


# ---------------------------------------------------------------------------
# Main census
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    curves = []
    all_ok = True

    for k in (16, 20, 24, 28, 32):
        p, c, st = find_pseudo_po(k)
        if p is None:
            all_ok = False
            curves.append({"k": k, "ok": False, "error": "no pseudo-Mersenne prime with prime twist order"})
            continue

        m = (p - 1) // 6
        e, E1, pts = identify_E1(p, st)
        if E1 is None:
            all_ok = False
            curves.append({"k": k, "p": p, "c": c, "ok": False,
                           "error": "could not identify #E_1"})
            continue

        t1 = p + 1 - E1
        C = t1 % p
        binom_verified = False
        Cbin = None
        if m <= 3000000:
            num = 1
            den = 1
            for i in range(1, m + 1):
                num = num * (2 * m + i) % p
                den = den * i % p
            Cbin = num * pow(den, -1, p) % p
            binom_verified = (Cbin == C)

        g = primitive_root(p)
        us = [pow(g, i, p) for i in range(6)]

        # Choose a base curve with prime order using C (from #E_1).
        b = None
        rb = None
        tb = None
        for bb in range(1, 2000):
            A = C * pow(bb, m, p) % p
            tt = trace_from_A(A, p)
            if tt is None:
                continue
            r = p + 1 - tt
            if is_prime(r):
                b = bb
                rb = r
                tb = tt
                break

        rec = {"k": k, "c": c, "p": p, "m": m, "six_traces": st,
               "E1_order": E1, "E1_exponent": e, "C": C,
               "C_binom": Cbin, "binom_verified": binom_verified,
               "base_b": b, "base_r": rb, "base_t": tb,
               "six_twists_ok": False, "sixth_power_ok": False,
               "nonzero_ok": False, "formal_group_ok": False,
               "formal_all_twists_ok": False, "phi_invariant": False,
               "dlp_ok": False, "rho_steps": None, "rho_seed": None,
               "baseline_generic": None, "baseline_order6": None,
               "ok": False}

        if b is None or rb is None or not is_prime(rb):
            all_ok = False
            rec["ok"] = False
            curves.append(rec)
            continue

        # Six sextic-twist Hasse values and the 6th-power invariance.
        vals = []
        twists_ok = True
        sixth_ok = True
        nonzero_ok = True
        for u in us:
            A = C * pow(u * b, m, p) % p
            tt = trace_from_A(A, p)
            vals.append(A)
            if tt is None or tt not in st:
                twists_ok = False
            if pow(A, 6, p) != pow(C, 6, p):
                sixth_ok = False
            if A == 0:
                nonzero_ok = False
        if set(vals) != set(t % p for t in st):
            twists_ok = False
        rec["six_twists_ok"] = twists_ok
        rec["sixth_power_ok"] = sixth_ok
        rec["nonzero_ok"] = nonzero_ok
        if not (twists_ok and sixth_ok and nonzero_ok):
            all_ok = False

        # Formal group series for the base curve and all six twist coefficients.
        beta = pow(g, (p - 1) // 3, p)
        formal_ok, w, bad = check_formal(b, p, beta)
        rec["formal_group_ok"] = formal_ok
        all_ok = all_ok and formal_ok
        all_twists_ok = True
        for u in us:
            bi = (u * b) % p
            ok_i, _, bad_i = check_formal(bi, p, beta)
            if not ok_i:
                all_twists_ok = False
        rec["formal_all_twists_ok"] = all_twists_ok
        all_ok = all_ok and all_twists_ok
        rec["phi_invariant"] = formal_ok  # same invariance check per series

        # Sample ECDLP instances on the prime-order base curve.
        # Find a non-identity point P on E_b (r prime => ord(P)=r).
        x = 2
        P = None
        while x < p:
            rhs = (x * x % p * x + b) % p
            if rhs != 0 and legendre(rhs, p) == 1:
                y = sqrt_mod(rhs, p)
                if mul(rb, (x, y), p) is None:
                    P = (x, y)
                    break
            x += 1
        if P is None or mul(rb, P, p) is not None:
            all_ok = False
            rec["ok"] = False
            curves.append(rec)
            continue

        rng = random.Random(1000 + k)
        dlp_ok = True
        steps_list = []
        seeds_used = []
        for inst in range(2):
            n = rng.randrange(1, rb)
            Q = mul(n, P, p)
            if mul(n, P, p) != Q:
                dlp_ok = False
                break
            rec_n, steps, seed = pollard_rho_solve(P, Q, rb, p)
            if rec_n != n:
                dlp_ok = False
                break
            steps_list.append(steps)
            seeds_used.append(seed)
        rec["dlp_ok"] = dlp_ok
        rec["rho_steps"] = steps_list
        rec["rho_seed"] = seeds_used
        rec["baseline_generic"] = math.sqrt(math.pi * rb / 2)
        rec["baseline_order6"] = math.sqrt(math.pi * rb / 12)
        if not dlp_ok:
            all_ok = False
        else:
            all_ok = all_ok and True

        rec["ok"] = bool(binom_verified or k > 24) and twists_ok and sixth_ok and nonzero_ok and formal_ok and all_twists_ok and dlp_ok
        # For k<=24 require the direct binomial check; for k=28,32 the
        # order-derived C is the independent certificate (binomial integer
        # is far too large to form explicitly).
        if k <= 24 and not binom_verified:
            rec["ok"] = False
            all_ok = False
        curves.append(rec)

    result = {
        "ok": bool(all_ok),
        "k_values": [16, 20, 24, 28, 32],
        "curves": curves,
        "all_passed": bool(all_ok),
    }
    # Compact final JSON line for the platform reproduce check.
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
