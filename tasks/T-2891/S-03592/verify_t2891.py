#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for Twisted Edwards completeness & extended coordinates."""
import json
import math
import time


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def is_sq(x, p):
    return x % p == 0 or pow(x % p, (p - 1) // 2, p) == 1


def curve_points(a, d, p):
    pts = []
    for x in range(p):
        x2 = (x * x) % p
        num = (1 - a * x2) % p
        den = (1 - d * x2) % p
        if den == 0:
            continue
        y2 = (num * pow(den, -1, p)) % p
        if y2 == 0:
            pts.append((x, 0))
        elif pow(y2, (p - 1) // 2, p) == 1:
            for y in range(1, p):
                if (y * y) % p == y2:
                    pts.append((x, y))
    return pts


def ed_add(P, Q, a, d, p):
    x1, y1 = P
    x2, y2 = Q
    eps = (d * x1 * x2 * y1 * y2) % p
    d1 = (1 + eps) % p
    d2 = (1 - eps) % p
    assert d1 != 0 and d2 != 0
    x3 = ((x1 * y2 + y1 * x2) * pow(d1, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(d2, -1, p)) % p
    return (x3, y3)


def ext_add(P, Q, a, d, p):
    X1, Y1, T1, Z1 = P
    X2, Y2, T2, Z2 = Q
    A = (X1 * X2) % p
    B = (Y1 * Y2) % p
    C = (d * T1 * T2) % p
    D = (Z1 * Z2) % p
    E = ((X1 + Y1) * (X2 + Y2) - A - B) % p
    Ff = (D - C) % p
    G = (D + C) % p
    H = (B - a * A) % p
    X3 = (E * Ff) % p
    Y3 = (G * H) % p
    T3 = (E * H) % p
    Z3 = (Ff * G) % p
    assert Z3 != 0
    assert (X3 * Y3 - T3 * Z3) % p == 0
    return (X3, Y3, T3, Z3)


def main():
    t0 = time.monotonic()
    # Test both untwisted (a=1) and twisted (a=-1 for p=1 mod 4) complete Edwards curves
    cases = [
        (1, 2, 13),
        (-1, 2, 13),
        (1, 3, 17),
        (-1, 3, 17),
        (1, 2, 29),
        (-1, 2, 29),
        (1, 6, 37),
        (-1, 6, 37),
    ]
    total_pairs = 0
    curves_ok = 0
    for a, d, p in cases:
        a %= p
        d %= p
        assert is_prime(p) and p > 2
        assert is_sq(a, p) and a != 0
        assert not is_sq(d, p)
        pts = curve_points(a, d, p)
        pt_set = set(pts)
        assert (0, 1) in pt_set and (0, p - 1) in pt_set
        for P in pts:
            assert ed_add(P, (0, 1), a, d, p) == P
            assert ed_add((0, 1), P, a, d, p) == P
            assert ed_add(P, ((-P[0]) % p, P[1]), a, d, p) == (0, 1)
            # Lift to non-unit Z to test general projective scaling
            Z1 = 3 % p
            eP = ((P[0] * Z1) % p, (P[1] * Z1) % p, (P[0] * P[1] * Z1) % p, Z1)
            for Q in pts:
                R = ed_add(P, Q, a, d, p)
                assert R in pt_set
                assert R == ed_add(Q, P, a, d, p)
                Z2 = 5 % p
                eQ = ((Q[0] * Z2) % p, (Q[1] * Z2) % p, (Q[0] * Q[1] * Z2) % p, Z2)
                eR = ext_add(eP, eQ, a, d, p)
                zi = pow(eR[3], -1, p)
                assert ((eR[0] * zi) % p, (eR[1] * zi) % p) == R
                total_pairs += 1
        curves_ok += 1

    out = {
        "ok": True,
        "curves_verified": curves_ok,
        "exhaustive_pairs_verified": total_pairs,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()
