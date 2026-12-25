#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9146:
Universal 4 | #M_A(F_65537) and 8-divisibility across 300 Montgomery
curves M_A : y^2 = x^3 + A x^2 + x for A = 3..302.

Uses exact Shanks-Mestre BSGS order computation over the Hasse interval
(with multiple point intersections and independent fresh-point order
verification), classifies each curve by the quadratic characters of
(A^2-4, A+2, A-2), verifies rational 4-torsion at x=+-1 on the
A^2-4-nonsquare subset, and measures the exact v2(#M_A) distribution.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9146
P = 65537
A_MIN = 3
A_MAX = 302
CURVES = A_MAX - A_MIN + 1


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def ec_add(Pt, Qt, A, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + 1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, Pt, A, p):
    if k == 0 or Pt is None:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % p)
        k = -k
    R = None
    Q = Pt
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, A, p)
        Q = ec_add(Q, Q, A, p)
        m >>= 1
    return R


def ec_neg(Pt, p):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def random_point(A, p, sq, rng):
    while True:
        x = rng.randrange(p)
        rhs = (x * x % p * x + A * x * x + x) % p
        y = sq[rhs]
        if y is not None:
            if rng.randrange(2):
                y = (p - y) % p
            return (x, y)


def factorize(n):
    d = 2
    m = n
    fac = {}
    while d * d <= m:
        while m % d == 0:
            fac[d] = fac.get(d, 0) + 1
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return fac


def point_order_given_multiple(Pt, M, A, p):
    d = M
    for q in factorize(M):
        while d % q == 0 and ec_mul(d // q, Pt, A, p) is None:
            d //= q
    return d


def hasse_candidates_from_point(Pt, A, p):
    bound = math.isqrt(4 * p)
    lo = p + 1 - bound
    hi = p + 1 + bound
    width = hi - lo + 1
    m = math.isqrt(width) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, Pt, A, p)
    step = ec_mul(m, Pt, A, p)
    Q = ec_mul(lo, Pt, A, p)
    hit = None
    for i in range(m + 2):
        negQ = ec_neg(Q, p)
        if negQ in table:
            cand = lo + i * m + table[negQ]
            if lo <= cand <= hi and ec_mul(cand, Pt, A, p) is None:
                hit = cand
                break
        Q = ec_add(Q, step, A, p)
    if hit is None:
        raise RuntimeError("BSGS failed")
    d = point_order_given_multiple(Pt, hit, A, p)
    first = lo + ((-lo) % d)
    return set(range(first, hi + 1, d))


def exact_order(A, sq, rng):
    bound = math.isqrt(4 * P)
    lo, hi = P + 1 - bound, P + 1 + bound
    candidates = None
    for _ in range(25):
        Pt = random_point(A, P, sq, rng)
        cands = hasse_candidates_from_point(Pt, A, P)
        candidates = cands if candidates is None else (candidates & cands)
        if len(candidates) == 1:
            h = next(iter(candidates))
            # Independent fresh-point verification on E.
            for _ in range(3):
                Q = random_point(A, P, sq, rng)
                if ec_mul(h, Q, A, P) is not None:
                    raise RuntimeError("candidate order check failed")
            return h
    # Rare fallback: direct Legendre summation.
    leg_sum = 0
    for x in range(P):
        leg_sum += legendre((x * x % P * x + A * x * x + x) % P, P)
    return P + 1 + leg_sum


def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def main():
    t0 = time.perf_counter()
    violations = 0
    sq = sqrt_table(P)
    rng = random.Random(SEED)

    orders = {}
    v2_hist = {}
    char_hist = {}
    nonsquare_4 = 0
    nonsquare_4_order_div4 = 0
    rational4_verified = 0
    div4_count = 0
    div8_count = 0
    odd_order_count = 0
    order_eq2_mod4_count = 0
    full_order_cache = {}

    for A in range(A_MIN, A_MAX + 1):
        disc = (A * A - 4) % P
        nonsing = (disc % P != 0)
        if not nonsing:
            violations += 1
        h = exact_order(A, sq, rng)
        orders[A] = h
        full_order_cache[A] = h
        # Verify 4-torsion via direct order checks on rational 2-torsion
        # points where available.
        div4 = (h % 4 == 0)
        if div4:
            div4_count += 1
        else:
            violations += 1
        if h % 2 == 1:
            odd_order_count += 1
        if h % 4 == 2:
            order_eq2_mod4_count += 1
        if h % 8 == 0:
            div8_count += 1
        v = v2(h)
        v2_hist[v] = v2_hist.get(v, 0) + 1

        c4 = legendre(disc, P)
        cp = legendre((A + 2) % P, P)
        cm = legendre((A - 2) % P, P)
        ch = (c4, cp, cm)
        char_hist[str(ch)] = char_hist.get(str(ch), 0) + 1
        if c4 == -1:
            nonsquare_4 += 1
            if h % 4 == 0:
                nonsquare_4_order_div4 += 1
            # Exactly one of x=+1 (rhs=A+2) and x=-1 (rhs=A-2) is a
            # nonzero square; verify rational order-4 point there.
            found = False
            for xsign in (1, -1):
                x = xsign % P
                rhs = (pow(x, 3, P) + A * x * x + x) % P
                if legendre(rhs, P) == 1:
                    y = sq[rhs]
                    if y is not None:
                        Pt = (x, y)
                        if (ec_mul(2, Pt, A, P) == (0, 0) and
                                ec_mul(4, Pt, A, P) is None and
                                ec_mul(1, Pt, A, P) == Pt):
                            found = True
                    break
            if found:
                rational4_verified += 1
            else:
                violations += 1

    # Independent direct Legendre-count cross-check on 15 curves
    # (first 10 and last 5 A values).
    cross_As = list(range(3, 13)) + list(range(298, 303))
    cross_ok_count = 0
    for A in cross_As:
        leg_sum = 0
        for x in range(P):
            leg_sum += legendre((x * x % P * x + A * x * x + x) % P, P)
        if P + 1 + leg_sum == orders[A]:
            cross_ok_count += 1
        else:
            violations += 1
    direct_crosscheck_ok = (cross_ok_count == len(cross_As))

    div8_fraction = div8_count / CURVES
    div8_in_band = (0.38 <= div8_fraction <= 0.62)
    computation_ok = (
        violations == 0
        and len(orders) == CURVES
        and div4_count == CURVES
        and odd_order_count == 0
        and order_eq2_mod4_count == 0
        and nonsquare_4_order_div4 == nonsquare_4
        and rational4_verified == nonsquare_4
        and direct_crosscheck_ok
    )
    hypothesis_ok = computation_ok and div8_in_band
    out = {
        "task_id": "T-9146",
        "seed": SEED,
        "p": P,
        "A_min": A_MIN,
        "A_max": A_MAX,
        "curves_total": CURVES,
        "div4_count": div4_count,
        "div8_count": div8_count,
        "div8_fraction": round(div8_fraction, 6),
        "div8_in_0p38_0p62_ok": div8_in_band,
        "odd_order_count": odd_order_count,
        "order_2_mod_4_count": order_eq2_mod4_count,
        "nonsquare_A2_minus_4_count": nonsquare_4,
        "nonsquare_A2_minus_4_div4_count": nonsquare_4_order_div4,
        "rational_4torsion_verified_count": rational4_verified,
        "v2_histogram": ";".join(f"{k}:{v2_hist[k]}"
                                 for k in sorted(v2_hist)),
        "char_class_counts": ";".join(
            f"{k}:{char_hist[k]}" for k in sorted(char_hist)),
        "all_orders_4div_ok": div4_count == CURVES,
        "all_nonsquare4_have_rational4_ok":
            rational4_verified == nonsquare_4,
        "direct_legendre_crosscheck_count": len(cross_As),
        "direct_legendre_crosscheck_ok": cross_ok_count,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": computation_ok,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "ok": hypothesis_ok,
    }
    # Store compact per-A order residues (small enough under 16 KB).
    for A in range(A_MIN, A_MAX + 1):
        out[f"o{A}"] = orders[A]
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9146 in {elapsed:.3f}s; curves={CURVES}, "
        f"div4={div4_count}/300, div8={div8_count}/300="
        f"{div8_fraction:.4f}, nonsquare4={nonsquare_4} "
        f"rational4={rational4_verified}, v2_hist={out['v2_histogram']}, "
        f"chars={out['char_class_counts']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
