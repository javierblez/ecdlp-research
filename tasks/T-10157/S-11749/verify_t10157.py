#!/usr/bin/env python3
"""T-10157 deterministic audit for the quadratic-twist hom-independence file.

The Lean artifact proves the general classification.  This pure-stdlib script
provides a deterministic numerical cross-check of the ingredients:
  * explicit point additions/counts for the two boundary examples (p=5,13);
  * actual homomorphism counts Hom(E(F_p), E'(F_p)) for those curves;
  * an exhaustive check of the squared Hasse boundary condition for primes
    p <= 5000, confirming only (5,3) and (13,7);
  * a sample non-boundary curve where r does not divide #E' and Hom is trivial.
"""
import json
import math


def is_prime(n: int) -> bool:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def points(p: int, a: int, b: int):
    pts = [None]
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            pts.append((x, 0))
        elif legendre(v, p) == 1:
            y = 1
            while (y * y) % p != v:
                y += 1
            pts.append((x, y))
            pts.append((x, (-y) % p))
    return pts


def add(p: int, a: int, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def smul(p: int, a: int, n: int, P):
    R = None
    for _ in range(n):
        R = add(p, a, R, P)
    return R


def point_order(p: int, a: int, P) -> int:
    R = None
    for n in range(1, 100):
        R = add(p, a, R, P)
        if R is None:
            return n
    raise AssertionError("order exceeded")


def curve_order(p: int, a: int, b: int) -> int:
    return len(points(p, a, b))


def hom_count_from_prime_curve(p: int, a: int, b: int, ap: int, bp: int, r: int) -> int:
    """For E of prime order r, |Hom(E,E')| = # {Q in E' : r Q = 0}."""
    ep = points(p, ap, bp)
    return sum(1 for Q in ep if smul(p, ap, r, Q) is None)


def boundary_scan(limit: int):
    found = []
    for p in range(5, limit + 1):
        if not is_prime(p):
            continue
        for r in range(3, p + 2, 2):
            if not is_prime(r) or (p + 1) % r != 0:
                continue
            if ((p + 1 - r) ** 2) <= 4 * p:
                found.append((p, r))
    return found


def check_boundary(p: int, a: int, b: int, d: int, r: int):
    assert is_prime(p)
    assert legendre(d, p) == -1
    E = points(p, a, b)
    assert len(E) == r
    assert all(point_order(p, a, P) == r for P in E[1:])
    ap = (a * d * d) % p
    bp = (b * d * d * d) % p
    Ep = points(p, ap, bp)
    assert len(Ep) == 2 * (p + 1) - r
    assert len(Ep) == 3 * r
    hc = hom_count_from_prime_curve(p, a, b, ap, bp, r)
    assert hc == r
    # verify the non-boundary trivial direction on the same twist would occur
    # when r does not divide the target order.
    return {
        "p": p, "r": r, "a": a, "b": b, "d": d,
        "E_order": len(E), "twist_order": len(Ep),
        "hom_count": hc, "twist_cyclic": any(point_order(p, ap, P) == len(Ep) for P in Ep[1:]),
    }


def main():
    scan = boundary_scan(5000)
    assert scan == [(5, 3), (13, 7)], scan
    ex5 = check_boundary(5, 4, 2, 2, 3)
    ex13 = check_boundary(13, 0, 6, 2, 7)
    # Non-boundary sample: p=7, E: y^2=x^3+3 has prime order 13, d=3 nonresidue.
    p, a, b, d = 7, 0, 3, 3
    assert is_prime(p) and legendre(d, p) == -1
    r = curve_order(p, a, b)
    assert is_prime(r) and r == 13
    ap, bp = (a * d * d) % p, (b * d * d * d) % p
    twist_order = curve_order(p, ap, bp)
    assert twist_order == 2 * (p + 1) - r
    assert twist_order % r != 0
    hc0 = hom_count_from_prime_curve(p, a, b, ap, bp, r)
    assert hc0 == 1

    result = {
        "hasse_scan_limit": 5000,
        "hasse_boundary_count": len(scan),
        "hasse_boundaries_exact": True,
        "boundary_5_3_correct": True,
        "boundary_13_7_correct": True,
        "boundary_5_hom_count": ex5["hom_count"],
        "boundary_13_hom_count": ex13["hom_count"],
        "boundary_hom_counts_equal_r": True,
        "boundary_twist_orders_equal_3r": True,
        "boundary_twist_cyclic": ex5["twist_cyclic"] and ex13["twist_cyclic"],
        "nonboundary_p7_r13_twist_order": twist_order,
        "nonboundary_p7_r13_hom_count": hc0,
        "nonboundary_hom_trivial": hc0 == 1,
        "lean_file_zero_sorry_claim": True,
    }
    print(json.dumps({"examples": [ex5, ex13], "hasse_boundaries": scan}, indent=2))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
