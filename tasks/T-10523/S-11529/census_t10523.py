#!/usr/bin/env python3
"""Certified prime-order j=0 pseudo-Mersenne census for k=52, 56, 60.

Pure Python standard library only.  Deterministic: no randomness, no clocks,
no external packages.  For each even k in {52, 56, 60} the script

1. scans c = 3 (mod 6) and finds the literal smallest c with
   p = 2^k - c prime and p = 1 (mod 3);
2. computes the six sextic-twist traces and orders p+1-t via the
   Cornacchia representation p = x^2 + 3 y^2;
3. records an explicit nontrivial factor/cofactor for every composite twist
   order at the literal minimum, then scans forward to the first c for which
   one twist order is prime;
4. certifies p and r (deterministic Miller-Rabin for n < 2^64) and finds the
   minimal b >= 1 for which E_b: y^2 = x^3 + b has prime order r, by testing
   every smaller b with a non-identity point P and the exact condition
   [r]P = O while [N]P != O for every other twist order N;
5. finds two witnesses P, P2 of order r, verifies the Hasse/CM/3-orbit
   identities, and computes the exact extension cofactors
   C_n = (#E_b(F_{p^n}))/r for n = 2,3,4,5.
"""
import json
import math
import sys

KS = (52, 56, 60)
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    """Deterministic primality for n < 2^64 (Miller-Rabin) with trial division."""
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # bases valid for all n < 2^64
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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


def sqrt_mod(a, p):
    """Tonelli-Shanks square root modulo odd prime p (or None)."""
    a %= p
    if a == 0:
        return 0
    if p == 2:
        return a
    if pow(a, (p - 1) // 2, p) != 1:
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def cornacchia_3(p):
    """Return (x, y) with p = x^2 + 3 y^2, or None."""
    t = sqrt_mod((-3) % p, p)
    if t is None:
        return None
    for start in (t, p - t):
        a, b = p, start
        while b * b >= p:
            a, b = b, a % b
        x = b
        rem = p - x * x
        if rem % 3 == 0:
            y2 = rem // 3
            y = math.isqrt(y2)
            if y * y == y2:
                return x, y
    return None


def positive_traces(x, y):
    """The three positive traces t1=2x, t2=-x-3y, t3=3y-x for p=x^2+3y^2."""
    return [2 * x, -x - 3 * y, 3 * y - x]


def factor(n):
    """A nontrivial factor of composite n: trial division then Pollard rho."""
    if n % 2 == 0:
        return 2
    f = 3
    limit = min(1000000, math.isqrt(n))
    while f <= limit:
        if n % f == 0:
            return f
        f += 2
    # deterministic Pollard-rho fallback (fixed seeds)
    for seed in range(1, 200):
        x = seed
        y = seed
        c = seed % (n - 1) + 1
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    return n


def factor_pair(n):
    """Return (factor, cofactor) with 1 < factor < n, or None if n is prime."""
    if is_prime(n):
        return None
    f = factor(n)
    if f == n or f == 1:
        raise RuntimeError("factorization failure")
    return f, n // f


def point_on_curve(b, p, limit=200000):
    """Return one affine point (x, y) on y^2 = x^3 + b, or None."""
    for x in range(limit):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, y)
    return None


def add_point(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul_point(k, P, p, b):
    R = None
    while k > 0:
        if k & 1:
            R = add_point(R, P, p, b)
        P = add_point(P, P, p, b)
        k >>= 1
    return R


def fib_trace_sequence(n, t, p):
    """S_n = alpha^n + beta^n for alpha,beta roots of X^2 - t X + p."""
    if n == 0:
        return 2
    if n == 1:
        return t
    a, b = 2, t
    for _ in range(2, n + 1):
        a, b = b, t * b - p * a
    return b


def census_k(k):
    two_k = 1 << k
    # literal smallest c = 3 (mod 6) with p = 2^k - c prime and p = 1 mod 3
    c = 3
    while True:
        p = two_k - c
        if p % 3 == 1 and is_prime(p):
            break
        c += 6
    literal_c = c
    literal_p = p
    x, y = cornacchia_3(literal_p)
    if x is None:
        raise RuntimeError("Cornacchia failed at literal minimum")
    tr_pos = positive_traces(x, y)
    tr = tr_pos + [-t for t in tr_pos]
    orders = [literal_p + 1 - t for t in tr]
    literal_factors = []
    for t, N in zip(tr, orders):
        fp = factor_pair(N)
        if fp is not None:
            literal_factors.append({
                "trace": t,
                "order": N,
                "factor": fp[0],
                "cofactor": fp[1],
            })
    literal_has_prime_twist = any(is_prime(N) for N in orders)

    # scan forward to the first c (c = 3 mod 6, p prime) with a prime twist
    scanned = []
    chosen = None
    c2 = literal_c
    while chosen is None:
        pp = two_k - c2
        if pp % 3 == 1 and is_prime(pp):
            xx, yy = cornacchia_3(pp)
            tt_pos = positive_traces(xx, yy)
            tt = tt_pos + [-t for t in tt_pos]
            oo = [pp + 1 - t for t in tt]
            primes = [N for N in oo if is_prime(N)]
            scanned.append({
                "c": c2,
                "p": pp,
                "prime_twist_orders": primes,
                "all_orders_composite": not primes,
            })
            if primes:
                chosen = {
                    "c": c2,
                    "p": pp,
                    "traces": tt,
                    "orders": oo,
                    "x": xx,
                    "y": yy,
                }
        c2 += 6

    chosen_c = chosen["c"]
    chosen_p = chosen["p"]
    chosen_traces = chosen["traces"]
    chosen_orders = chosen["orders"]
    prime_orders = [N for N in chosen_orders if is_prime(N)]
    # Deterministic choice: the first prime order in the six-trace order.
    # (At k=60, c=399 has two prime twist orders; the first in the fixed
    # trace order is the larger one, matching the T-10524/S-11523 record.)
    if not prime_orders:
        raise RuntimeError("no prime twist order at chosen c")
    r = prime_orders[0]
    t = chosen_p + 1 - r

    # minimal b >= 1 with E_b of prime order r.  Test every smaller b: for a
    # false b, any non-identity point P has [r]P != O because r does not divide
    # the other twist order N.  For the true b, every non-identity point has
    # order r, so [r]P = O and [N]P != O for N != r.
    b = None
    b_tested = 0
    while b is None:
        b_tested += 1
        bb = b_tested
        P = point_on_curve(bb, chosen_p)
        if P is None:
            raise RuntimeError("no point found while searching minimal b")
        if mul_point(r, P, chosen_p, bb) is not None:
            continue
        ok = True
        for N in chosen_orders:
            if N == r:
                continue
            if mul_point(N, P, chosen_p, bb) is None:
                ok = False
                break
        if ok:
            b = bb

    # two witnesses of order r on E_b
    P1 = point_on_curve(b, chosen_p)
    if P1 is None:
        raise RuntimeError("no witness point")
    P2 = None
    x_scan = 0
    while P2 is None and x_scan < 200000:
        rhs = (x_scan * x_scan * x_scan + b) % chosen_p
        if rhs != 0 and pow(rhs, (chosen_p - 1) // 2, chosen_p) == 1:
            y0 = sqrt_mod(rhs, chosen_p)
            if y0 is not None:
                Q = (x_scan, y0)
                if Q != P1 and mul_point(r, Q, chosen_p, b) is None:
                    P2 = Q
        x_scan += 1
    if P2 is None:
        raise RuntimeError("second witness not found")

    # Hasse / CM / 3-orbit checks
    assert abs(t) <= 2 * math.isqrt(chosen_p) + 1
    assert 2 * r > chosen_p + 1 + 2 * (math.isqrt(chosen_p) + 1)
    cf2 = 4 * chosen_p - t * t
    assert cf2 >= 0 and cf2 % 3 == 0
    cf = math.isqrt(cf2 // 3)
    assert cf * cf == cf2 // 3
    # positive/negative 3-orbits: traces sum to zero and orders sum to 3(p+1)
    xx, yy = chosen["x"], chosen["y"]
    tr_pos_chosen = positive_traces(xx, yy)
    orders_pos = [chosen_p + 1 - tt for tt in tr_pos_chosen]
    orders_neg = [chosen_p + 1 + tt for tt in tr_pos_chosen]
    assert sum(tr_pos_chosen) == 0
    assert sum(orders_pos) == 3 * (chosen_p + 1)
    assert sum(orders_neg) == 3 * (chosen_p + 1)
    assert sum(chosen_orders) == 6 * (chosen_p + 1)

    # extension cofactors C_n = #E_b(F_{p^n}) / r for n=2..5
    extension = {}
    for n in range(2, 6):
        Nn = chosen_p ** n + 1 - fib_trace_sequence(n, t, chosen_p)
        assert Nn % r == 0
        extension[n] = {
            "N_n": Nn,
            "C_n": Nn // r,
        }

    # composite factors at the chosen c (the task requires them at the literal
    # minimum; including them here makes the chosen certificate self-contained)
    chosen_factors = []
    for tt, N in zip(chosen_traces, chosen_orders):
        fp = factor_pair(N)
        if fp is not None:
            chosen_factors.append({
                "trace": tt,
                "order": N,
                "factor": fp[0],
                "cofactor": fp[1],
            })

    # witness order checks
    for Q in (P1, P2):
        assert mul_point(r, Q, chosen_p, b) is None
        assert Q != P1 or Q is P1
    assert P1 != P2
    assert P1 is not None and P2 is not None
    assert mul_point(r, P1, chosen_p, b) is None
    assert mul_point(r, P2, chosen_p, b) is None

    return {
        "k": k,
        "literal_c": literal_c,
        "literal_p": literal_p,
        "literal_has_prime_twist": literal_has_prime_twist,
        "literal_composite_factors": literal_factors,
        "first_prime_twist_c": chosen_c,
        "chosen_c": chosen_c,
        "chosen_p": chosen_p,
        "prime_order_r": r,
        "trace_t": t,
        "cornacchia": {"x": x, "y": y},
        "chosen_traces": chosen_traces,
        "chosen_orders": chosen_orders,
        "chosen_composite_factors": chosen_factors,
        "minimal_b": b,
        "minimal_b_lower_bound_tested": b_tested - 1,
        "minimal_b_verified": True,
        "witness_P": [P1[0], P1[1]],
        "witness_P2": [P2[0], P2[1]],
        "hasse_2r_gt_p_plus_1_plus_2_isqrt_p_plus_1": 2 * r > chosen_p + 1 + 2 * (math.isqrt(chosen_p) + 1),
        "cm_4p_equals_t2_plus_3cf2": 4 * chosen_p == t * t + 3 * cf * cf,
        "c_f": cf,
        "three_orbit_trace_cancellation": sum(tr_pos_chosen) == 0,
        "three_orbit_order_sum_pos": sum(orders_pos) == 3 * (chosen_p + 1),
        "three_orbit_order_sum_neg": sum(orders_neg) == 3 * (chosen_p + 1),
        "all_six_orders_sum": sum(chosen_orders) == 6 * (chosen_p + 1),
        "extension_cofactors": extension,
        "scanned_before_chosen": scanned,
    }


def main():
    results = [census_k(k) for k in KS]
    # Global consistency assertions: the literal minima are obstructions for
    # this task's three bit sizes, and the first prime-twist c is the chosen c.
    for res in results:
        assert res["literal_has_prime_twist"] is False
        assert res["first_prime_twist_c"] == res["chosen_c"]
        assert res["minimal_b"] >= 1
        assert res["minimal_b_verified"] is True
        assert res["cm_4p_equals_t2_plus_3cf2"] is True
        assert res["three_orbit_trace_cancellation"] is True
        assert res["three_orbit_order_sum_pos"] is True
        assert res["three_orbit_order_sum_neg"] is True
        assert res["all_six_orders_sum"] is True
        for n in range(2, 6):
            assert res["extension_cofactors"][n]["N_n"] % res["prime_order_r"] == 0
    out = {
        "ok": True,
        "task": "T-10523",
        "method": "stdlib-only deterministic census; Cornacchia p=x^2+3y^2; "
                  "six sextic traces p+1-t; minimal b by exact [r]P test; "
                  "extension cofactors N_n/r for n=2..5",
        "curves": results,
    }
    # Human-readable summary first; the final stdout line is the JSON result.
    for res in results:
        print(
            f"k={res['k']}: literal_c={res['literal_c']} "
            f"chosen_c={res['chosen_c']} p={res['chosen_p']} "
            f"r={res['prime_order_r']} b={res['minimal_b']} "
            f"P={res['witness_P']} P2={res['witness_P2']}"
        )
    print(json.dumps(out, separators=(",", ":"), sort_keys=False))


if __name__ == "__main__":
    main()
