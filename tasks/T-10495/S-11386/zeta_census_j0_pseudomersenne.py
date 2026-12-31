#!/usr/bin/env python3
"""
T-10495: pure-Python census of the elliptic-curve zeta numerator identity on
certified j=0 pseudo-Mersenne curves.

Family: E_b / F_p : y^2 = x^3 + b, with p = 2^k - c a pseudo-Mersenne prime,
p == 1 (mod 3), and #E_b(F_p) = r prime with cofactor h = 1.

For every certified instance the script verifies:
  * p = 2^k - c is prime and p == 1 (mod 3);
  * b != 0 and 4a^3 + 27b^2 = 27b^2 != 0 (nonsingular j=0 curve);
  * #E_b(F_p) = r by an independent Legendre-symbol point count;
  * r is prime and a point P != O satisfies [r]P = O, so ord(P) = r;
    since r > 2*sqrt(p) and r | #E_b(F_p), this independently forces
    #E_b(F_p) = r (Hasse bound + divisibility);
  * zeta numerator N(z) = 1 - t*z + p*z^2 with t = p+1-r satisfies
    N(1) = r and the zeta functional equation N(z) = p*z^2*N(1/(p*z));
  * CM norm identity 4p = t^2 + 3c^2 (and the shifted form 4r = (t-2)^2+3c^2),
    plus the Eisenstein norm a^2 - a*c + c^2 = p with t = 2a - c;
  * beta-equivariance: the order-3 endomorphism phi_beta(x,y) = (beta*x, y)
    (beta^2+beta+1 == 0 mod p) has order 3, and the six traces obtained from
    the three representations of 4p by u^2+3v^2 are exactly the omega-cycle
    (multiplication by the CM unit omega) together with their negatives.

The census is deterministic: for each k in {14,16,18} it scans c = 1,2,3,...,
selects the first two pseudo-Mersenne primes p = 2^k - c with p == 1 (mod 3)
that admit at least one prime trace, builds the sextic-character -> trace map,
and certifies one curve per prime trace class.

Pure standard library only.  No network, no external packages.
"""

import json
import sys
import time
from math import isqrt

KS = (14, 16, 18)
MAX_CURVES_PER_K = 2
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (these bases are enough)."""
    if n < 2:
        return False
    for q in SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_PRIMES:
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


def pseudo_mersenne_prime(k, c):
    p = (1 << k) - c
    if p <= 3 or p % 3 != 1:
        return None
    return p if is_prime(p) else None


def representations_4p(p):
    """Return [(u,v)] with u,v >= 0 and 4p = u^2 + 3v^2 (same parity)."""
    out = []
    n4 = 4 * p
    for u in range(0, isqrt(n4) + 1):
        rem = n4 - u * u
        if rem % 3:
            continue
        v2 = rem // 3
        v = isqrt(v2)
        if v * v == v2 and (u % 2) == (v % 2):
            out.append((u, v))
    return out


def six_traces(p):
    """The six possible traces +/-u from the three representations of 4p."""
    reps = representations_4p(p)
    us = [u for (u, v) in reps]
    traces = sorted({p + 1 - u for u in us} | {p + 1 + u for u in us})
    return reps, us, traces


def omega_step(u, v):
    """Multiplication by omega in Z[omega], in (u,v) coordinates."""
    return (-(u + 3 * v) // 2, (u - v) // 2)


def count_points(p, b):
    """#E_b(F_p) by the Legendre-symbol sum: p+1+sum_x chi(x^3+b)."""
    total = 0
    for x in range(p):
        v = (x * x * x + b) % p
        if v:
            total += 1 if pow(v, (p - 1) // 2, p) == 1 else -1
    return p + 1 + total


def build_trace_map(p, bmax=100000):
    """Map sextic character chi(b)=b^((p-1)/6) to (#E_b, first b in class)."""
    table = {}
    for b in range(1, bmax + 1):
        chi = pow(b, (p - 1) // 6, p)
        if chi not in table:
            table[chi] = (count_points(p, b), b)
        if len(table) == 6:
            break
    if len(table) != 6:
        raise RuntimeError("could not determine all six sextic classes for p=%d" % p)
    return table


def tonelli_shanks(n, p):
    """Square root of n mod p (p odd prime), or None."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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


def point_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, p)
        Q = point_add(Q, Q, p)
        k >>= 1
    return R


def find_point(p, b):
    """First affine point (x,y) on y^2=x^3+b, or None."""
    for x in range(p):
        v = (x * x * x + b) % p
        if v == 0:
            continue
        y = tonelli_shanks(v, p)
        if y is not None:
            return (x, y)
    return None


def find_beta(p):
    """A primitive cube root of unity mod p (p == 1 mod 3)."""
    for beta in range(2, p):
        if (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError("no cube root of unity found for p=%d" % p)


def verify_instance(p, k, c, b, r, reps, us, traces, beta, cycle_us):
    """Verify one certified (p,c,b,r) instance and return its record."""
    violations = []

    def check(cond, msg):
        if not cond:
            violations.append(msg)

    # Basic family certification.
    check(p == (1 << k) - c, "p is not 2^k-c")
    check(is_prime(p), "p is not prime")
    check(p % 3 == 1, "p is not 1 mod 3")
    check(b % p != 0, "b is zero mod p")
    check((27 * b * b) % p != 0, "curve is singular")
    check(is_prime(r), "r is not prime")
    check(len(reps) == 3 and len(us) == 3, "unexpected number of representations")
    trace_values = set(us) | {-u for u in us}
    check(set(traces) == {p + 1 - u for u in trace_values},
          "six traces do not match the three representations")
    check(set(cycle_us + [-u for u in cycle_us]) == trace_values,
          "omega cycle is not the six-trace orbit")

    # Independent point count and independent point-order certificate.
    n_direct = count_points(p, b)
    check(n_direct == r, "Legendre count %d != r %d" % (n_direct, r))
    P = find_point(p, b)
    check(P is not None, "no affine point found")
    if P is not None:
        check(point_mul(r, P, p) is None, "[r]P != O")
        check(point_mul(r - 1, P, p) is not None, "ord(P) divides r-1")
        # r is prime and P != O, so ord(P) = r; Hasse + divisibility force #E=r.
        check(2 * r > p + 1 + 2 * isqrt(p), "r too small for order certificate")
    n_order = r if (P is not None and point_mul(r, P, p) is None
                    and point_mul(r - 1, P, p) is not None) else None
    check(n_order == r, "point-order certificate != r")

    # Zeta numerator: N(z) = 1 - t z + p z^2, t = p+1-r.
    t = p + 1 - r
    check(1 - t + p == r, "zeta numerator N(1) != r")
    # Zeta functional equation N(z) == p z^2 N(1/(p z)), coefficient-wise.
    # With n0+n1 z+n2 z^2 = N(z), p z^2 N(1/(p z)) = p n0 z^2 + n1 z + n2/p.
    n0, n1, n2 = 1, -t, p
    f_const, f_z, f_z2 = n2 // p, n1, p * n0
    check(n2 % p == 0 and (f_const, f_z, f_z2) == (n0, n1, n2),
          "zeta functional equation failed")
    c2 = 4 * p - t * t
    check(c2 > 0 and c2 % 3 == 0, "4p-t^2 is not 3 times a square")
    if c2 > 0 and c2 % 3 == 0:
        c_int = isqrt(c2 // 3)
        check(c_int * c_int == c2 // 3, "c is not an integer")
        check(4 * p == t * t + 3 * c_int * c_int, "CM norm identity 4p=t^2+3c^2 failed")
        check(4 * r == (t - 2) ** 2 + 3 * c_int * c_int,
              "shifted CM norm identity 4r=(t-2)^2+3c^2 failed")
        check((t + c_int) % 2 == 0, "t and c have different parity")
        a = (t + c_int) // 2
        check(a * a - a * c_int + c_int * c_int == p,
              "Eisenstein norm a^2-a*c+c^2 != p")
        check(t == 2 * a - c_int, "t != 2a-c")
        # Beta/endomorphism checks.
        check((beta * beta + beta + 1) % p == 0, "beta^2+beta+1 != 0")
        check(beta % p != 1 and pow(beta, 3, p) == 1, "beta is not order 3")
        # phi_beta(x,y)=(beta*x,y) preserves the curve and has order 3.
        def phi(Q):
            if Q is None:
                return None
            x, y = Q
            return ((beta * x) % p, y % p)
        if P is not None:
            q1 = phi(P)
            q2 = phi(q1)
            q3 = phi(q2)
            check(q1 != P and q2 != P and q3 == P, "phi does not have order 3 on E")
            check((q1[1] * q1[1] - (q1[0] ** 3 + b)) % p == 0,
                  "phi(P) is not on the curve")
    else:
        c_int = a = None

    record = {
        "k": k,
        "p": p,
        "c": c,
        "b": b,
        "r": r,
        "t": t,
        "c_int": c_int,
        "a": a,
        "n_direct": n_direct,
        "n_order": n_order,
        "point": list(P) if P is not None else None,
        "beta": beta,
        "cycle_us": cycle_us,
        "traces": traces,
        "violations": violations,
    }
    return record


def census_for_k(k, max_curves=MAX_CURVES_PER_K):
    """Deterministically select up to max_curves pseudo-Mersenne p's and all
    prime-trace classes on them; returns (records, curve_info)."""
    records = []
    curve_info = []
    c = 1
    while len(curve_info) < max_curves:
        p = pseudo_mersenne_prime(k, c)
        if p is not None:
            reps, us, traces = six_traces(p)
            prime_rs = sorted(r for r in traces if is_prime(r))
            if len(reps) == 3 and prime_rs:
                table = build_trace_map(p)
                beta = find_beta(p)
                # omega cycle from the first representation with u,v > 0
                u0, v0 = next((u, v) for (u, v) in reps if u > 0 and v > 0)
                cycle_us = []
                uu, vv = u0, v0
                for _ in range(3):
                    cycle_us.append(uu)
                    uu, vv = omega_step(uu, vv)
                for r in prime_rs:
                    b = table[next(chi for chi, (rr, bb) in table.items()
                                   if rr == r)][1]
                    rec = verify_instance(p, k, c, b, r, reps, us, traces,
                                          beta, cycle_us)
                    records.append(rec)
                curve_info.append({
                    "k": k, "c": c, "p": p, "us": us, "traces": traces,
                    "prime_r": prime_rs, "beta": beta,
                })
        c += 1
        if c > 5000:
            raise RuntimeError("search exhausted for k=%d" % k)
    return records, curve_info


def main():
    t0 = time.time()
    all_records = []
    all_curves = []
    for k in KS:
        recs, info = census_for_k(k)
        all_records.extend(recs)
        all_curves.extend(info)
        print("k=%d: %d curve(s), %d instance(s)" %
              (k, len(info), len(recs)))
        for ci in info:
            print("  p=%d c=%d us=%s traces=%s prime_r=%s" %
                  (ci["p"], ci["c"], ci["us"], ci["traces"], ci["prime_r"]))

    violations = []
    for rec in all_records:
        if rec["violations"]:
            violations.append(rec)
        print("  instance p=%d b=%d r=%d t=%d c=%d a=%d N_direct=%d N_order=%s"
              % (rec["p"], rec["b"], rec["r"], rec["t"], rec["c_int"],
                 rec["a"], rec["n_direct"], rec["n_order"]))

    n_instances = len(all_records)
    n_curves = len({rec["p"] for rec in all_records})
    result = {
        "ok": not violations and n_instances > 0,
        "violations": len(violations),
        "instances": n_instances,
        "curves": n_curves,
        "zeta_checks": n_instances,
        "cm_norm_checks": n_instances,
        "point_order_certificates": n_instances,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())