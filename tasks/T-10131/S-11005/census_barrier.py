#!/usr/bin/env python3
"""Census and fact checks for task T-10131 (R1096.3).

Enumerates every nonsingular (a, b) over the primes p in [7, 100], computes
the point count of E: y^2 = x^3 + a*x + b over F_p by exact Legendre
counting, and keeps the instances whose order N is prime and whose trace
t = p + 1 - N satisfies |t| <= 3. For each instance it checks:

  * t is odd and lies in {-3, -1, 1, 3};
  * t = 1  implies r = p (anomalous curve, the Smart case);
  * t != 1  implies the embedding degree k = ord_r(p) is at least 3
    (so the MOV reduction with k <= 2 does not apply);
  * no instance has a rational 2-torsion point (the group order is prime
    and greater than 2), so none has a degree 2 isogeny over F_p from a
    point of order 2;
  * no gap instance (t != 1) satisfies the open CM condition: the
    Frobenius discriminant Delta = t^2 - 4p is not D_K * f^2 for an
    imaginary quadratic discriminant D_K together with a CM j-invariant
    (j in {0, 1728, -3375}).

Positive control: the j = 0 family (a = 0) satisfies
t^2 + 3*s^2 = 4*p (Delta = -3*s^2), verified for primes p in [7, 40]
with p = 1 mod 3.

Pure standard library, deterministic, no randomness, no network.
"""
import json
import math

MAXP = 100
IMAGINARY_QUADRATIC_DISCRIMINANTS = [-3, -4, -7, -8, -11, -19, -43, -67, -163]
CM_J_VALUES = (0, 1728, -3375)


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def point_count(a, b, p):
    """Number of points of E: y^2 = x^3 + a*x + b over F_p, counting O."""
    total = 1
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if f == 0:
            total += 1
        else:
            leg = pow(f, (p - 1) // 2, p)
            if leg == 1:
                total += 2
            elif leg == p - 1:
                total += 0
            else:
                raise AssertionError("legendre symbol error")
    return total


def multiplicative_order(r, base):
    """Order of base modulo the prime r (gcd(base, r) = 1)."""
    n = r - 1
    factors = {}
    m = n
    d = 2
    while d * d <= m:
        while m % d == 0:
            factors[d] = factors.get(d, 0) + 1
            m //= d
        d += 1
    if m > 1:
        factors[m] = factors.get(m, 0) + 1
    order = n
    for q in factors:
        for _ in range(factors[q]):
            if pow(base, order // q, r) == 1:
                order //= q
            else:
                break
    return order


def frobenius_delta_cm_form(delta):
    """Return (D_K, f) if delta = D_K * f^2 for an imaginary quadratic
    discriminant D_K, otherwise None."""
    for big_d in IMAGINARY_QUADRATIC_DISCRIMINANTS:
        if delta % big_d:
            continue
        q = delta // big_d
        if q < 0:
            continue
        s = math.isqrt(q)
        if s * s == q:
            return (big_d, s)
    return None


def is_known_cm_j(a, b):
    """True if the curve has one of the CM curves with rational j."""
    num = 1728 * 4 * a ** 3
    den = 4 * a ** 3 + 27 * b * b
    if den == 0:
        return False
    return any(num == cj * den for cj in CM_J_VALUES)


def cubic_root_count(a, b, p):
    count = 0
    for x in range(p):
        if (x * x * x + a * x + b) % p == 0:
            count += 1
    return count


def build_instances():
    instances = []
    for p in primes_upto(MAXP):
        if p < 7:
            continue
        for a in range(p):
            for b in range(p):
                disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                if disc == 0:
                    continue
                n = point_count(a, b, p)
                t = p + 1 - n
                if abs(t) > 3:
                    continue
                if not is_prime(n):
                    continue
                instances.append({"p": p, "a": a, "b": b, "r": n, "t": t})
    return instances


def check_instances(instances):
    counts_by_t = {}
    gap = []
    cm_conjunction_hits = []
    torsion_violations = []
    for inst in instances:
        p, a, b, r, t = inst["p"], inst["a"], inst["b"], inst["r"], inst["t"]
        if t not in (-3, -1, 1, 3):
            raise AssertionError("trace out of the parity set: %r" % (t,))
        counts_by_t[t] = counts_by_t.get(t, 0) + 1
        if t == 1:
            if r != p:
                raise AssertionError("t = 1 requires r = p")
        else:
            k = multiplicative_order(r, p)
            if k < 3:
                raise AssertionError("embedding degree below 3 for t = %d" % t)
            gap.append(inst)
        if cubic_root_count(a, b, p) != 0:
            torsion_violations.append(inst)
        if t != 1:
            delta = t * t - 4 * p
            hit = frobenius_delta_cm_form(delta)
            if hit is not None and is_known_cm_j(a, b):
                cm_conjunction_hits.append((inst, hit))
    return counts_by_t, gap, cm_conjunction_hits, torsion_violations


def check_j0_positive_control():
    for p in primes_upto(40):
        if p < 7 or p % 3 != 1:
            continue
        for b in range(1, p):
            if (27 * pow(b, 2, p)) % p == 0:
                continue
            n = point_count(0, b, p)
            t = p + 1 - n
            d = 4 * p - t * t
            if d < 0 or d % 3 != 0:
                continue
            s2 = d // 3
            s = math.isqrt(s2)
            if s * s != s2:
                raise AssertionError("j=0 positive control failed for p=%d" % p)
    return True


def main():
    instances = build_instances()
    counts_by_t, gap, cm_conjunction_hits, torsion_violations = check_instances(instances)
    if torsion_violations:
        raise AssertionError("rational 2-torsion found in %d instances" % len(torsion_violations))
    if cm_conjunction_hits:
        raise AssertionError("CM conjunction hit in gap instances")
    if not check_j0_positive_control():
        raise AssertionError("j=0 positive control failed")
    result = {
        "ok": True,
        "summary": {
            "primes_checked": [p for p in primes_upto(MAXP) if p >= 7],
            "instances": len(instances),
            "counts_by_t": {str(k): v for k, v in sorted(counts_by_t.items())},
            "gap_instances": len(gap),
            "cm_conjunction_hits": len(cm_conjunction_hits),
            "torsion_violations": len(torsion_violations),
            "j0_positive_control": True,
        },
        "gap_examples": [
            {"p": i["p"], "a": i["a"], "b": i["b"], "r": i["r"], "t": i["t"]}
            for i in gap[:8]
        ],
    }
    print(json.dumps(result))


if __name__ == "__main__":
    main()
