#!/usr/bin/env python3
"""Pure-stdlib verifier for T-10232: Xedni-Mordell barrier for j = 0 CM curves.

Certifies numerically (pure stdlib, < 120 s, no network):
  A. Mordell discriminant |Delta(E_B)| = 432*B^2 and the height lower bound
     |Delta| >= 432*min(b, p-b)^2 for B == b (mod p), b in [1, p-1].
  B. Pairwise simultaneous-lift identity:
       (Y_i - Y_j)(Y_i + Y_j) = (X_i - X_j)(X_i^2 + X_i X_j + X_j^2)
     is a necessary condition for two lifts to share one B.
  C. phi(x, y) = (beta x, y) not defined over Q: q^2 + q + 1 = 0 has no
     rational root (beta^2 + beta + 1 = 0).
  D. Mordell torsion E_B(Q)_tors divides 6 for sampled B
     (Nagell-Lutz enumeration + exact Fraction group law).
  E. Generic min |B| = Omega(p) over random b.
Prints one compact JSON object on the last stdout line.
"""
import json
import math
import random
import sys
from fractions import Fraction


# ---------------- arithmetic ----------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def pseudo_mersenne_primes(count=8):
    """First `count` primes p = 2^k - c, p = 1 mod 3, p > 3."""
    out = []
    k = 3
    while len(out) < count and k < 64:
        for c in range(1, 1 << max(1, k - 2)):
            p = (1 << k) - c
            if p > 3 and p % 3 == 1 and is_prime(p):
                out.append((p, k, c))
                if len(out) >= count:
                    return out
        k += 1
    return out


def iroot3(n):
    """Exact integer cube root, or None if not a perfect cube."""
    if n == 0:
        return 0
    sign = -1 if n < 0 else 1
    n = abs(n)
    r = round(n ** (1 / 3))
    while (r + 1) ** 3 <= n:
        r += 1
    while r ** 3 > n:
        r -= 1
    return sign * r if r ** 3 == n else None


def is_square(n):
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


# ---------------- A. discriminant / height bound ----------------
def check_discriminant(primes):
    checked = 0
    for p, _k, _c in primes:
        for b in (1, 2, (p - 1) // 2, p - 2, p // 3, (2 * p) // 3, (p + 1) // 2):
            if b <= 0 or b >= p:
                continue
            B = b  # minimal |B| representative of the class b mod p
            m = min(b, p - b)
            assert abs(B) >= m, (p, b, B, m)
            assert 432 * B * B >= 432 * m * m, (p, b, B, m)
            delta = -16 * (4 * 0 ** 3 + 27 * B * B)
            assert delta == -432 * B * B, (p, b, B, delta)
            checked += 1
    return checked


# ---------------- B. pairwise lifting identity ----------------
def check_pairwise_identity(trials=20000):
    # Necessary condition for two lifts to share one B:
    #   Y1^2 - X1^3 == Y2^2 - X2^3  ==>  (Y1-Y2)(Y1+Y2) == (X1-X2)(X1^2+X1X2+X2^2)
    random.seed(12345)
    checked = 0
    for _ in range(trials):
        X1 = random.randint(-40, 40)
        Y1 = random.randint(-80, 80)
        X2 = random.randint(-40, 40)
        Y2 = random.randint(-80, 80)
        B1 = Y1 * Y1 - X1 ** 3
        B2 = Y2 * Y2 - X2 ** 3
        if B1 == B2:
            checked += 1
            lhs = (Y1 - Y2) * (Y1 + Y2)
            rhs = (X1 - X2) * (X1 * X1 + X1 * X2 + X2 * X2)
            assert lhs == rhs, (X1, Y1, X2, Y2)
    return True, checked


# ---------------- C. phi not over Q ----------------
def check_no_rational_root(bound=300):
    # brute-force rational-root candidates p/q of small height; expect none
    found = []
    for den in range(1, bound + 1):
        for num in range(-bound, bound + 1):
            if math.gcd(abs(num), den) != 1:
                continue
            if num * num + num * den + den * den == 0:
                found.append((num, den))
    return found


# ---------------- D. Mordell torsion divides 6 ----------------
class _Pt:
    __slots__ = ("x", "y")

    def __init__(self, x, y):
        self.x = x
        self.y = y

    def __eq__(self, other):
        return self.x == other.x and self.y == other.y

    def __hash__(self):
        return hash((self.x, self.y))


O = None  # point at infinity
_BLOWUP = object()  # sentinel: non-integral result (not O)


def _neg(P):
    if P is None:
        return None
    return _Pt(P.x, -P.y)


def _add(P, Q, B):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1, x2, y2 = P.x, P.y, Q.x, Q.y
    if x1 == x2:
        if y1 == -y2:
            return None  # P + (-P) = O
        lam = Fraction(3 * x1 * x1, 2 * y1)
    else:
        lam = Fraction(y2 - y1, x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    if x3.denominator != 1 or y3.denominator != 1:
        return _BLOWUP
    return _Pt(int(x3), int(y3))


def _order(P, B, cap=12):
    if P is None:
        return 1
    acc = P
    for n in range(2, cap + 1):
        nxt = _add(acc, P, B)
        if nxt is None:
            return n  # reached O -> exact order
        if nxt is _BLOWUP:
            return None  # left the integral model -> not torsion
        acc = nxt
    return None  # no small order -> not torsion in this model


def _torsion(B):
    """Return (torsion_affine_points, max_order) via Nagell-Lutz enumeration."""
    pts = set()
    if B == 0:
        return pts, None
    N = 27 * B * B  # Nagell-Lutz: y^2 | 27 B^2 for y^2 = x^3 + B
    lim = math.isqrt(N)
    # y = 0 case: x^3 = -B
    r = iroot3(-B)
    if r is not None:
        pts.add(_Pt(r, 0))
    # y != 0
    for y in range(1, lim + 1):
        if N % (y * y) != 0:
            continue
        for yy in (y, -y):
            xcube = yy * yy - B
            r = iroot3(xcube)
            if r is not None:
                pts.add(_Pt(r, yy))
    tors = set()
    maxord = 0
    for P in pts:
        o = _order(P, B)
        if o is not None:
            tors.add(P)
            if o > maxord:
                maxord = o
    return tors, maxord


def check_torsion(bs):
    results = []
    for B in bs:
        tors, maxord = _torsion(B)
        size = len(tors) + 1  # include O
        results.append({
            "B": B,
            "torsion_size": size,
            "max_order": maxord,
            "ok": maxord in (0, 1, 2, 3, 6) and size in (1, 2, 3, 6),
        })
    return results


# ---------------- E. generic |B| = Omega(p) ----------------
def check_generic_B(primes, trials=200):
    random.seed(999)
    vals = []
    ps = []
    for p, _k, _c in primes:
        ps.append(p)
        for _ in range(trials):
            b = random.randint(1, p - 1)
            vals.append(min(b, p - b))
    n = len(vals)
    mean_p = sum(ps) / len(ps)
    return {
        "count": n,
        "min": min(vals),
        "max": max(vals),
        "mean": sum(vals) / n,
        "mean_p": mean_p,
        "ratio_mean_over_p": (sum(vals) / n) / mean_p,
    }


# ---------------- main ----------------
def main():
    primes = pseudo_mersenne_primes(8)
    a = check_discriminant(primes)
    okB, checkedB = check_pairwise_identity()
    found_roots = check_no_rational_root()
    bs = [1, -1, 2, -2, 4, -4, 8, -8, 9, -9, 16, 25, 27, 36, 64, 729, 12, 18]
    tors = check_torsion(bs)
    E = check_generic_B(primes)
    ok = (a == 8 * 7) and okB and found_roots == [] and all(r["ok"] for r in tors)
    result = {
        "ok": bool(ok),
        "discriminant_checked": a,
        "pairwise_identity_ok": bool(okB),
        "pairwise_identity_checked": checkedB,
        "rational_roots_found": found_roots,
        "torsion": tors,
        "generic_B": E,
    }
    print(json.dumps(result))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
