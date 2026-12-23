#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7435 (twisted Edwards complete addition).

Checks non-vanishing denominators, closure, identity, inverse, commutativity,
and associativity of the unified twisted Edwards addition law on Ed25519 and
10 generated complete twisted Edwards curves (a square, d nonsquare).
"""
from __future__ import annotations

import json
import random
import time

MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
ED_P = 2 ** 255 - 19
ED_A = (-1) % ED_P
ED_D = (-121665 * pow(121666, -1, ED_P)) % ED_P


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in MR_BASES[:12]:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n: int) -> int:
    if n % 2 == 0:
        n += 1
    while not is_probable_prime(n):
        n += 2
    return n


def sqrt_mod(a: int, p: int) -> int | None:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    if p % 8 == 5:
        x = pow(a, (p + 3) // 8, p)
        if x * x % p != a:
            x = x * pow(2, (p - 1) // 4, p) % p
        return x if x * x % p == a else None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def on_curve(Pt, a: int, d: int, p: int) -> bool:
    x, y = Pt
    return (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0


def te_add(Pt, Qt, a: int, d: int, p: int):
    x1, y1 = Pt
    x2, y2 = Qt
    t = x1 * x2 * y1 * y2 % p
    den_x = (1 + d * t) % p
    den_y = (1 - d * t) % p
    assert den_x != 0 and den_y != 0
    x3 = (x1 * y2 + y1 * x2) * pow(den_x, -1, p) % p
    y3 = (y1 * y2 - a * x1 * x2) * pow(den_y, -1, p) % p
    return (x3, y3)


def sample_points(a: int, d: int, p: int, rng: random.Random, count: int):
    pts = []
    tries = 0
    while len(pts) < count and tries < count * 1000 + 1000:
        tries += 1
        x = rng.randrange(p)
        num = (1 - a * x * x) % p
        den = (1 - d * x * x) % p
        if den == 0:
            continue
        y2 = num * pow(den, -1, p) % p
        y = sqrt_mod(y2, p)
        if y is None:
            continue
        for yy in (y, (-y) % p):
            Pt = (x, yy)
            if on_curve(Pt, a, d, p) and Pt not in pts:
                pts.append(Pt)
                if len(pts) >= count:
                    break
    assert len(pts) == count
    return pts


def generated_complete_curves():
    curves = []
    for bits in (16, 20, 24, 28, 32, 36, 40, 44, 48, 52):
        p = next_prime(2 ** (bits - 1) + 17)
        # a is always square (4 = 2^2), d is smallest nonsquare.
        a = 4 % p
        d = 2
        while pow(d, (p - 1) // 2, p) != p - 1:
            d += 1
        assert pow(a, (p - 1) // 2, p) == 1
        assert pow(d, (p - 1) // 2, p) == p - 1
        assert a != 0 and d != 0 and a != d
        curves.append((f"generated-{bits}", p, a, d))
    return curves


def check_curve(name: str, p: int, a: int, d: int):
    assert is_probable_prime(p)
    assert pow(a, (p - 1) // 2, p) == 1
    assert pow(d, (p - 1) // 2, p) == p - 1
    rng = random.Random(0x324000 + p % 100000)
    pts = sample_points(a, d, p, rng, 64)
    identity = (0, 1 % p)
    assert on_curve(identity, a, d, p)
    checked_pairs = 0
    checked_assoc = 0
    for _ in range(200):
        P = rng.choice(pts)
        Q = rng.choice(pts)
        R = rng.choice(pts)
        # closure, commutativity, identity, inverse, nonzero denominators
        S = te_add(P, Q, a, d, p)
        S2 = te_add(Q, P, a, d, p)
        assert S == S2 and on_curve(S, a, d, p)
        assert te_add(P, identity, a, d, p) == P
        assert te_add(identity, P, a, d, p) == P
        invP = ((-P[0]) % p, P[1])
        assert on_curve(invP, a, d, p)
        assert te_add(P, invP, a, d, p) == identity
        # associativity
        assert te_add(te_add(P, Q, a, d, p), R, a, d, p) == \
            te_add(P, te_add(Q, R, a, d, p), a, d, p)
        checked_pairs += 1
        checked_assoc += 1
    return checked_pairs, checked_assoc


def main() -> None:
    t0 = time.time()
    total_pairs = 0
    total_assoc = 0
    curves = [("ed25519", ED_P, ED_A, ED_D)] + generated_complete_curves()
    for name, p, a, d in curves:
        cp, ca = check_curve(name, p, a, d)
        total_pairs += cp
        total_assoc += ca
    assert len(curves) == 11
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curves_checked": len(curves),
        "pairs_checked": total_pairs,
        "associativity_checked": total_assoc,
        "denominators_nonzero": True,
        "closed": True,
        "ed25519_checked": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
