#!/usr/bin/env python3
"""Certified prime-order j=0 pseudo-Mersenne census for k=44 and k=48.

Pure Python standard library.  Deterministic, fixed search order, no
randomness and no external dependencies.

For each k in {44, 48} the script does the following.

1. Scan c = 3 (mod 6) upward and find the literal smallest c with
   p = 2^k - c prime and p == 1 (mod 3).
2. Compute the Cornacchia representation p = x^2 + 3 y^2 and the six
   Frobenius traces of the j=0 sextic-twist class,
       t in {+t1, -t1, +t2, -t2, +t3, -t3},
   where, with a = x + y and c_e = 2 y (Eisenstein norm element
   pi = a + c_e*omega, a^2 - a c_e + c_e^2 = p),
       t1 = 2a - c_e,  t2 = -a - c_e,  t3 = 2c_e - a.
3. At the literal smallest c, record whether any twist order p+1-t is
   prime.  Every composite order is accompanied by an explicit nontrivial
   factor and cofactor.  If the literal c has no prime twist, continue to
   the next c = 3 (mod 6) with prime p and record the same complete six
   order table for every prime-p c until the first c with a prime twist.
4. For the selected c, let r be its unique prime twist order.  Certify
   p and r by complete trial division.  Find the smallest b >= 1 such that
   E_b: y^2 = x^3 + b over F_p has order r: for each b, take the first
   non-identity point P with y != 0 and test [r]P = O.  Since r is prime,
   this gives ord(P) = r; the Hasse threshold 2r > p + 1 + 2(isqrt(p)+1)
   then forces #E_b(F_p) = r exactly.  A second witness P2 with a different
   x-coordinate is also certified to satisfy [r]P2 = O.
5. Verify the CM identity 4p = t^2 + 3 c_f^2 for the curve trace and for
   every signed trace, the exact 3-orbit cancellation t1+t2+t3 = 0, the
   extension orders N_n = p^n + 1 - V_n (V_0=2, V_1=t,
   V_n = t V_{n-1} - p V_{n-2}) with exact cofactors C_n = N_n/r for
   n = 2..5, and the GHS cost dominance p^(2-2/n) > sqrt(pi*r/12).

The final stdout line is the JSON object {"ok": true}.  A detailed
ECDLP_RESULT_JSON line is printed just before it.
"""

import json
import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 90

MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
PI_DEC = Decimal(
    "3.14159265358979323846264338327950288419716939937510"
    "58209749445923078164062862089986280348253421170679"
)


# ---------------------------------------------------------------------------
# Primality and factorization
# ---------------------------------------------------------------------------

def is_prime(n):
    """Deterministic Miller-Rabin for n < 2^64 (valid base set)."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def is_prime_trial(n):
    """Complete trial-division primality certificate (deterministic)."""
    if n < 2:
        return False
    lim = math.isqrt(n)
    sieve = bytearray(b"\x01") * (lim + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(lim) + 1):
        if sieve[i]:
            start = i * i
            sieve[start:lim + 1:i] = b"\x00" * (((lim - start) // i) + 1)
    for q in range(2, lim + 1):
        if sieve[q] and n % q == 0:
            return n == q
    return True


def find_factor(n):
    """Return a nontrivial factor of composite n, or raise."""
    if n % 2 == 0:
        return 2
    q = 3
    while q * q <= n and q <= 500000:
        if n % q == 0:
            return q
        q += 2
    # Deterministic Floyd cycle-finding Pollard rho with c retries.  The
    # iteration cap prevents a pathological cycle from hanging the census.
    for c in range(1, 1000):
        x = 2
        y = 2
        d = 1
        it = 0
        while d == 1 and it < 300000:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
            it += 1
        if 1 < d < n:
            return d
    raise ArithmeticError("factorization failed for %d" % n)


# ---------------------------------------------------------------------------
# Finite-field arithmetic for j=0 curves y^2 = x^3 + b
# ---------------------------------------------------------------------------

def tonelli_shanks(n, p):
    """Square root of n modulo the odd prime p (n a quadratic residue)."""
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i == m:
                raise ArithmeticError("Tonelli-Shanks failure")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia3(p):
    """Return (x, y) with x^2 + 3 y^2 = p for prime p == 1 (mod 3)."""
    assert p % 3 == 1
    root = tonelli_shanks(-3 % p, p)
    for rt in (min(root, p - root), max(root, p - root)):
        a, b = p, rt
        while b * b > p:
            a, b = b, a % b
        x = b
        y2 = (p - x * x) // 3
        if y2 >= 0:
            y = math.isqrt(y2)
            if y * y == y2 and x * x + 3 * y * y == p:
                return x, y
    raise ArithmeticError("Cornacchia failed for p=%d" % p)


def six_traces(x, y):
    """Return the six signed traces and the three-orbit traces (t1,t2,t3)."""
    a = x + y
    ce = 2 * y
    t1 = 2 * a - ce
    t2 = -a - ce
    t3 = 2 * ce - a
    assert t1 + t2 + t3 == 0
    six = [t1, -t1, t2, -t2, t3, -t3]
    assert sum(six) == 0
    return six, (t1, t2, t3)


def ec_add(P, Q, p):
    """Affine addition on y^2 = x^3 + b over F_p; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    """Double-and-add scalar multiplication; None is the point at infinity."""
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        k >>= 1
        if k:
            Q = ec_add(Q, Q, p)
    return R


def find_point(b, p, skip_x=None):
    """Deterministic first non-identity point on E_b with nonzero y."""
    x = 0
    while True:
        if x != skip_x:
            rhs = (x * x % p * x + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                y = tonelli_shanks(rhs, p)
                assert (y * y - rhs) % p == 0
                return (x, y)
        x += 1


def order_entry(t, n):
    """Describe twist order n = p+1-t; give an explicit factor if composite."""
    if is_prime(n):
        return {"trace": t, "order": n, "prime": True, "factor": None}
    f = find_factor(n)
    assert 1 < f < n and n % f == 0
    return {
        "trace": t,
        "order": n,
        "prime": False,
        "factor": f,
        "cofactor": n // f,
    }


def minimal_curve_for_order(p, r):
    """Smallest b >= 1 with E_b(F_p) of prime order r."""
    b = 1
    while True:
        P = find_point(b, p)
        if ec_mul(r, P, p) is None:
            # r is prime, P != O, so ord(P) = r.  The Hasse threshold forces
            # #E_b(F_p) = r because 2r exceeds the Hasse upper bound.
            assert 2 * r > p + 1 + 2 * (math.isqrt(p) + 1)
            return b, P
        b += 1


# ---------------------------------------------------------------------------
# Per-k census
# ---------------------------------------------------------------------------

def analyze(k):
    assert k % 2 == 0, "this census uses the c == 3 (mod 6) class for even k"

    # 1. Literal smallest c with p = 2^k - c prime and p == 1 (mod 3).
    literal_c = 3
    while True:
        literal_p = (1 << k) - literal_c
        if literal_p % 3 == 1 and is_prime(literal_p):
            break
        literal_c += 6
    assert is_prime_trial(literal_p)

    lx, ly = cornacchia3(literal_p)
    literal_six, literal_orbit = six_traces(lx, ly)
    literal_orders = [order_entry(t, literal_p + 1 - t) for t in literal_six]
    literal_primes = [o for o in literal_orders if o["prime"]]
    for o in literal_primes:
        assert is_prime_trial(o["order"])

    # 2. Selected c: literal c if it already has a prime twist, otherwise the
    # next c = 3 (mod 6) with prime p and a prime twist.  Every prime-p c
    # before the selected one is recorded with its complete six-order table.
    intermediate = []
    if literal_primes:
        chosen_c = literal_c
        chosen_p = literal_p
        chosen_x, chosen_y = lx, ly
        chosen_six = literal_six
        chosen_orbit = literal_orbit
        chosen_orders = literal_orders
        chosen_primes = literal_primes
    else:
        intermediate.append({"c": literal_c, "p": literal_p,
                             "orders": literal_orders})
        c = literal_c + 6
        while True:
            p = (1 << k) - c
            if p % 3 == 1 and is_prime(p):
                x, y = cornacchia3(p)
                six, orbit = six_traces(x, y)
                orders = [order_entry(t, p + 1 - t) for t in six]
                primes = [o for o in orders if o["prime"]]
                if primes:
                    chosen_c = c
                    chosen_p = p
                    chosen_x, chosen_y = x, y
                    chosen_six = six
                    chosen_orbit = orbit
                    chosen_orders = orders
                    chosen_primes = primes
                    break
                intermediate.append({"c": c, "p": p, "orders": orders})
            c += 6

    assert len(chosen_primes) == 1, "expected a unique prime twist order"
    t_curve = chosen_primes[0]["trace"]
    r = chosen_primes[0]["order"]
    assert is_prime_trial(r)

    # 3. Minimal b and two explicit witnesses.
    b, P = minimal_curve_for_order(chosen_p, r)
    P2 = find_point(b, chosen_p, skip_x=P[0])
    assert P2 != P
    assert ec_mul(r, P, chosen_p) is None
    assert ec_mul(r, P2, chosen_p) is None
    for Q in (P, P2):
        x, y = Q
        assert (y * y - (x * x % chosen_p * x + b)) % chosen_p == 0
        assert y != 0

    # 4. CM identities, orbit cancellation, and extension orders.
    a_e = chosen_x + chosen_y
    c_e = 2 * chosen_y
    assert a_e * a_e - a_e * c_e + c_e * c_e == chosen_p
    assert chosen_orbit == (2 * a_e - c_e, -a_e - c_e, 2 * c_e - a_e)

    cf_by_trace = {}
    for t in chosen_six:
        num = 4 * chosen_p - t * t
        assert num > 0 and num % 3 == 0
        cf2 = num // 3
        cf = math.isqrt(cf2)
        assert cf * cf == cf2
        cf_by_trace[t] = cf
    assert 4 * chosen_p == t_curve * t_curve + 3 * cf_by_trace[t_curve] ** 2
    assert sum(chosen_orbit) == 0 and sum(chosen_six) == 0

    V = [2, t_curve]
    for n in range(2, 6):
        V.append(t_curve * V[-1] - chosen_p * V[-2])
    extensions = []
    for n in range(2, 6):
        N_n = chosen_p ** n + 1 - V[n]
        assert N_n % r == 0
        C_n = N_n // r
        assert C_n * r == N_n
        ghs = Decimal(chosen_p) ** (Decimal(2) - Decimal(2) / n)
        rho = (PI_DEC * Decimal(r) / Decimal(12)).sqrt()
        assert ghs > rho
        extensions.append({
            "n": n,
            "V_n": str(V[n]),
            "N_n": str(N_n),
            "r_divides_N_n": True,
            "C_n": str(C_n),
            "C_n_exact": True,
            "ghs_p_pow_2_minus_2_over_n": str(ghs),
            "rho_sqrt_pi_r_over_12": str(rho),
            "ghs_dominates": True,
        })

    hasse_upper = chosen_p + 1 + 2 * (math.isqrt(chosen_p) + 1)
    assert 2 * r > hasse_upper

    return {
        "ok": True,
        "k": k,
        "literal_min_c": literal_c,
        "literal_min_p": str(literal_p),
        "literal_min_p_prime_trial_division": True,
        "literal_min_has_prime_twist": bool(literal_primes),
        "literal_min_obstruction": {
            "orders": literal_orders,
            "prime_orders": literal_primes,
            "composite_orders_with_explicit_factors": [
                o for o in literal_orders if not o["prime"]],
        },
        "chosen_c": chosen_c,
        "chosen_p": str(chosen_p),
        "chosen_p_prime_trial_division": True,
        "chosen_c_minimal_with_prime_twist": True,
        "chosen_c_equals_literal_min": chosen_c == literal_c,
        "prime_p_scanned_before_chosen": intermediate,
        "eisenstein": {
            "x": chosen_x,
            "y": chosen_y,
            "a": a_e,
            "c_e": c_e,
            "norm_eq_p": a_e * a_e - a_e * c_e + c_e * c_e == chosen_p,
        },
        "orbit_traces": {
            "t1": chosen_orbit[0],
            "t2": chosen_orbit[1],
            "t3": chosen_orbit[2],
            "sum": sum(chosen_orbit),
            "cancellation": sum(chosen_orbit) == 0,
        },
        "six_traces": chosen_six,
        "chosen_orders": chosen_orders,
        "prime_order": {"trace": t_curve, "r": str(r)},
        "curve": {
            "b": b,
            "form": "y^2 = x^3 + %d" % b,
            "r": str(r),
            "r_prime_trial_division": True,
            "trace": t_curve,
            "P": [P[0], P[1]],
            "P2": [P2[0], P2[1]],
            "rP_is_O": True,
            "rP2_is_O": True,
            "P_neq_P2": True,
            "hasse_upper_threshold": hasse_upper,
            "2r_gt_threshold": 2 * r > hasse_upper,
            "4p_eq_t2_plus_3cf2": True,
            "c_f_for_curve_trace": cf_by_trace[t_curve],
        },
        "extensions": extensions,
    }


def main():
    ks = [int(a) for a in sys.argv[1:]] or [44, 48]
    results = [analyze(k) for k in ks]
    ok = all(row["ok"] for row in results)
    summary = {
        "ok": ok,
        "task": "T-10512",
        "k_values": ks,
        "literal_min_c": {r["k"]: r["literal_min_c"] for r in results},
        "chosen_c": {r["k"]: r["chosen_c"] for r in results},
        "chosen_p_bits": {r["k"]: int(r["chosen_p"]).bit_length() for r in results},
        "minimal_b": {r["k"]: r["curve"]["b"] for r in results},
        "prime_orders": {r["k"]: r["prime_order"]["r"] for r in results},
        "literal_prime_twist": {r["k"]: r["literal_min_has_prime_twist"]
                               for r in results},
        "all_chosen_curves_certified": ok,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))
    print(json.dumps({"ok": ok}))


if __name__ == "__main__":
    main()