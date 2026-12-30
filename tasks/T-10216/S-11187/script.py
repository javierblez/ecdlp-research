#!/usr/bin/env python3
"""Deterministic census for T-10216.

Enumerates certified prime-order short Weierstrass curves E/F_p:
    y^2 = x^3 + a*x + b,  p prime, 101 <= p <= 500,
with group order r = #E(F_p) = p+1-t prime and r > 3.

For each curve it forms the 3-division polynomial
    psi_3(x) = 3x^4 + 6a x^2 + 12b x - a^2
and factors it over F_p using only gcd(psi_3, x^(p^d)-x), d=1,2.
No external packages are used.
"""
import json
import sys

P_MIN, P_MAX = 101, 500
PER_P_CAP = 20
MIN_PER_CLASS = 20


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


def primes_in(lo, hi):
    return [p for p in range(lo, hi + 1) if is_prime(p)]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    """#E(F_p) by direct x-sweep (p <= 500)."""
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif legendre(rhs, p) == 1:
            n += 2
    return n


def trim(f, p):
    f = list(f)
    while len(f) > 1 and f[-1] % p == 0:
        f.pop()
    return f


def poly_divmod(a, b, p):
    """Return (quotient, remainder) for polynomials with coefficients mod p."""
    a = trim(a[:], p)
    b = trim(b[:], p)
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("polynomial division by zero")
    q = [0] * max(0, len(a) - len(b) + 1)
    inv_lead = pow(b[-1], -1, p)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        coeff = a[-1] * inv_lead % p
        shift = len(a) - len(b)
        q[shift] = coeff
        for i, bi in enumerate(b):
            a[i + shift] = (a[i + shift] - coeff * bi) % p
        a = trim(a, p)
    return q, a


def poly_gcd(a, b, p):
    a = trim(a[:], p)
    b = trim(b[:], p)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    inv = pow(a[-1], -1, p)
    return [(c * inv) % p for c in a]


def poly_mul_mod(a, b, f, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    _, r = poly_divmod(res, f, p)
    return trim(r, p)


def poly_pow_mod(base, exp, f, p):
    result = [1]
    base = trim(base[:], p)
    while exp > 0:
        if exp & 1:
            result = poly_mul_mod(result, base, f, p)
        base = poly_mul_mod(base, base, f, p)
        exp >>= 1
    return result


def degree(f, p):
    f = trim(f[:], p)
    return len(f) - 1


def psi3_coeffs(p, a, b):
    """Ascending coefficients of psi_3 = 3x^4 + 6a x^2 + 12b x - a^2."""
    return [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]


def partition_from_gcds(f, p):
    """Return the irreducible-degree partition of f using d=1,2 gcds."""
    x = [0, 1]
    g1 = poly_gcd(f, poly_sub(poly_pow_mod(x, p, f, p), x, p), p)
    g2 = poly_gcd(f, poly_sub(poly_pow_mod(x, p * p, f, p), x, p), p)
    d1 = degree(g1, p)
    d2 = degree(g2, p)
    if (d2 - d1) % 2 != 0:
        raise ArithmeticError("non-integer quadratic count")
    q = (d2 - d1) // 2
    rem = 4 - d1 - 2 * q
    if rem not in (0, 3, 4):
        raise ArithmeticError("unexpected residual degree %d" % rem)
    parts = [1] * d1 + [2] * q
    if rem:
        parts.append(rem)
    return tuple(sorted(parts))  # ascending, e.g. (1,3) or (1,1,1,1)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        av = a[i] if i < len(a) else 0
        bv = b[i] if i < len(b) else 0
        out[i] = (av - bv) % p
    return trim(out, p)


def sqrt_mod_loop(a, p):
    a %= p
    for y in range(p):
        if (y * y) % p == a:
            return y
    return None


def inv(a, p):
    return pow(a % p, -1, p)


def ec_add(P, Q, p, a):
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
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    while k > 0:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


def torsion3_points(p, a, b, expected_partition):
    """Return the 3-torsion points (affine plus O) if psi_3 splits completely."""
    f = psi3_coeffs(p, a, b)
    part = partition_from_gcds(f, p)
    if part != expected_partition:
        return None, part
    # Linear factors are exactly the F_p roots of psi_3.
    x = [0, 1]
    g1 = poly_gcd(f, poly_sub(poly_pow_mod(x, p, f, p), x, p), p)
    # Evaluate the linear factor g1 directly (monic) to get its roots.
    def eval_poly(coeffs, x0, p):
        v = 0
        for c in reversed(coeffs):
            v = (v * x0 + c) % p
        return v
    roots = [r for r in range(p) if eval_poly(g1, r, p) == 0]
    points = []
    for r in roots:
        rhs = (r * r * r + a * r + b) % p
        y = sqrt_mod_loop(rhs, p)
        if y is None:
            return None, part
        points.append((r, y))
        if y != 0:
            points.append((r, (-y) % p))
    # Verify each affine point is on the curve and has exact order 3.
    for Q in points:
        if (Q[1] * Q[1] - (Q[0] ** 3 + a * Q[0] + b)) % p != 0:
            return None, part
        if ec_mul(3, Q, p, a) is not None:
            return None, part
    # Deduplicate (the two y-values are distinct for p > 2).
    points = list(dict.fromkeys(points))
    if len(points) != 8:
        return None, part
    return points + [None], part



def twist_check(p, a, b, t):
    """Verify the quadratic twist has full rational 3-torsion."""
    d = next(d for d in range(2, p) if legendre(d, p) == -1)
    ap = (d * d * a) % p
    bp = (d * d * d * b) % p
    r_twist = count_points(p, ap, bp)
    expected = p + 1 + t
    part = partition_from_gcds(psi3_coeffs(p, ap, bp), p)
    pts, _ = torsion3_points(p, ap, bp, (1, 1, 1, 1))
    ok = (r_twist == expected and part == (1, 1, 1, 1)
          and pts is not None and len(pts) == 9 and r_twist % 9 == 0)
    return {
        "p": p, "a": a, "b": b, "d": d,
        "a_prime": ap, "b_prime": bp,
        "curve_order": r_twist,
        "expected_twist_order": expected,
        "twist_order_matches": r_twist == expected,
        "twist_full_3_torsion": (len(pts) == 9 if pts else False),
        "twist_points_count": len(pts) if pts else 0,
        "psi3_prime_partition": list(part),
        "twist_9_dividing_order": (r_twist % 9 == 0),
        "ok": ok,
    }


def main():
    primes = primes_in(P_MIN, P_MAX)
    class_counts = {}
    partition_counts = {}
    examples = {}
    violations = []
    curves_checked = 0
    primes_with_curves = set()
    twist_checked = 0
    twist_failures = []
    twist_first = None
    j0_curves_checked = 0
    j0_violations = []

    for p in primes:
        found_this_p = 0
        a_values = list(range(1, p)) + [0]
        for a in a_values:
            if found_this_p >= PER_P_CAP:
                break
            for b in range(p):
                if found_this_p >= PER_P_CAP:
                    break
                if (4 * a ** 3 + 27 * b * b) % p == 0:
                    continue
                r = count_points(p, a, b)  # group order r = #E(F_p)
                t = p + 1 - r  # Frobenius trace; r = p+1-t
                if not is_prime(r) or r <= 3:
                    continue
                curves_checked += 1
                primes_with_curves.add(p)
                part = partition_from_gcds(psi3_coeffs(p, a, b), p)
                partition_counts[part] = partition_counts.get(part, 0) + 1
                pm = p % 3
                tm = t % 3
                cls = (pm, tm)
                class_counts[cls] = class_counts.get(cls, 0) + 1
                allowed = {(2, 1): {(4,)}, (2, 2): {(4,)},
                           (1, 0): {(2, 2)},
                           (1, 1): {(1, 3), (1, 1, 1, 1)}}.get(cls, set())
                if part not in allowed:
                    violations.append((p, a, b, r, t, part, cls))
                if part not in examples:
                    examples[part] = {"p": p, "a": a, "b": b, "r": r, "t": t,
                                      "partition": list(part)}
                if part == (1, 1, 1, 1):
                    info = twist_check(p, a, b, t)
                    twist_checked += 1
                    if not info["ok"]:
                        twist_failures.append((p, a, b, info))
                    if twist_first is None:
                        twist_first = info
                found_this_p += 1
                if found_this_p >= PER_P_CAP:
                    break

    # Explicit j=0 (a=0) edge census: all b with 27 b^2 != 0 mod p.
    for p in primes:
        for b in range(p):
            if (27 * b * b) % p == 0:
                continue
            r = count_points(p, 0, b)
            if not is_prime(r) or r <= 3:
                continue
            t = p + 1 - r
            part = partition_from_gcds(psi3_coeffs(p, 0, b), p)
            j0_curves_checked += 1
            cls = (p % 3, t % 3)
            allowed = {(2, 1): {(4,)}, (2, 2): {(4,)},
                       (1, 0): {(2, 2)},
                       (1, 1): {(1, 3), (1, 1, 1, 1)}}[cls]
            bad = part not in allowed
            if part == (1, 1, 1, 1):
                info = twist_check(p, 0, b, t)
                if not info["ok"]:
                    bad = True
            if bad:
                j0_violations.append((p, b, r, t, part, cls))

    result = {
        "ok": (len(violations) == 0 and len(examples) == 4
               and twist_checked == partition_counts.get((1, 1, 1, 1), 0)
               and not twist_failures and twist_first is not None
               and not j0_violations),
        "task": "T-10216",
        "curves_checked": curves_checked,
        "primes_covered": len(primes_with_curves),
        "violations": len(violations),
        "valid_classes": len(class_counts),
        "class_counts": {"%d,%d" % k: v for k, v in sorted(class_counts.items())},
        "partition_counts": {"%s" % (",".join(map(str, k))): v
                            for k, v in sorted(partition_counts.items())},
        "examples": {",".join(map(str, k)): v for k, v in examples.items()},
        "twist_checked": twist_checked,
        "twist_failures": len(twist_failures),
        "j0_curves_checked": j0_curves_checked,
        "j0_violations": len(j0_violations),
        "twist_example": twist_first,
        "four_partitions_exhibited": len(examples) == 4,
    }
    # Human-readable summary (the final stdout line is machine-readable).
    print("curves_checked=%d primes_covered=%d violations=%d classes=%d" % (
        curves_checked, len(primes_with_curves), len(violations), len(class_counts)))
    print("partitions=" + json.dumps({",".join(map(str, k)): v
                                      for k, v in sorted(partition_counts.items())}))
    print("examples=" + json.dumps({",".join(map(str, k)): v
                                    for k, v in examples.items()}, sort_keys=True))
    print("twist_checked=%d twist_failures=%d j0_curves=%d j0_violations=%d" % (
        twist_checked, len(twist_failures), j0_curves_checked, len(j0_violations)))
    if twist_first:
        print("twist=" + json.dumps(twist_first, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
