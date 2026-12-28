#!/usr/bin/env python3
"""
T-9999 verifier: exact CM phi-invariance and negation-equivariance of the
a = 0 Miller tangent/chord/vertical line functions, on certified prime-order
j = 0 pseudo-Mersenne curves (k = 16, 18, 20).

Pure Python standard library only.  Deterministic.  Prints a compact JSON
object on the final stdout line prefixed by ECDLP_RESULT_JSON:.

Definitions (matching Main.lean):
  millerTan   (x1,y1,x,y) = 3*x1^2*(x-x1) + 2*y1^2
  millerChord (x1,y1,x2,y2,x,y) = (y2-y1)*(x-x1) + y1*(x2-x1)
  millerVert  (xR,x) = x - xR
All arithmetic is exact in F_p or F_r.
"""

import json
import math
import random

CURVES = [
    {"k": 16, "p": 65437,   "b": 2512,   "r": 65929,   "c": 99,   "lam": 13506},
    {"k": 18, "p": 261223,  "b": 2391,   "r": 262237,  "c": 921,  "lam": 43146},
    {"k": 20, "p": 1046659, "b": 1027,   "r": 1048633, "c": 1917, "lam": 475734},
]

SEED = 9999


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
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


def inv(a, p):
    return pow(a % p, p - 2, p)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n, p):
    """Square root of n mod p (p odd prime), or None."""
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def on_curve(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + b)) % p == 0


def point_add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) % p * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) % p * inv((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(n, P, p, b):
    R = None
    Q = P
    n %= (1 << 300)
    while n > 0:
        if n & 1:
            R = point_add(R, Q, p, b)
        Q = point_add(Q, Q, p, b)
        n >>= 1
    return R


def count_E(b, p):
    """Exact #E_b(F_p) by the Legendre sum: p + 1 + sum_x chi(x^3+b)."""
    total = p + 1
    for x in range(p):
        v = (x * x % p * x + b) % p
        l = legendre(v, p)
        if l == 1:
            total += 1
        elif l == -1:
            total -= 1
    return total


def find_base_point(b, p, seed):
    """Deterministic non-identity point on E_b via a seeded x search."""
    rng = random.Random(seed)
    for _ in range(100000):
        x = rng.randrange(p)
        v = (x * x % p * x + b) % p
        if legendre(v, p) == 1:
            y = tonelli_shanks(v, p)
            if y is not None:
                return (x, y)
    raise RuntimeError("no base point found")


def cube_root_of_unity(p):
    """Primitive cube root beta mod p (p = 1 mod 3)."""
    # brute force small candidates is fine for p ~ 1e6; use a primitive root.
    # Find a generator g and set beta = g^((p-1)/3).
    def is_primitive(g, p):
        return pow(g, (p - 1) // 3, p) != 1 and pow(g, p - 1, p) == 1
    # factor p-1 for a full generator test
    n = p - 1
    fac = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fac.append(m)
    for g in range(2, p):
        if all(pow(g, n // q, p) != 1 for q in fac):
            beta = pow(g, (p - 1) // 3, p)
            if beta != 1 and (beta * beta + beta + 1) % p == 0:
                return beta
    raise RuntimeError("no primitive cube root")


def main():
    rng = random.Random(SEED)
    violations = []
    checked = 0
    curve_rows = []

    for ci, C in enumerate(CURVES):
        k, p, b, r, c, lam = C["k"], C["p"], C["b"], C["r"], C["c"], C["lam"]

        def chk(cond, msg):
            if not cond:
                violations.append(f"k={k}: {msg}")

        # ---- curve / order certification ----
        chk(p == (1 << k) - c, "p != 2^k - c")
        chk(p % 3 == 1, "p != 1 mod 3")
        chk(is_prime(p), "p not prime")
        chk(is_prime(r), "r not prime")
        chk(r % 3 == 1, "r != 1 mod 3")
        chk(b % p != 0, "b == 0 mod p")
        chk((4 * pow(b, 3, p) + 27 * 0) % p != 0 or b % p != 0, "singular curve")
        chk(count_E(b, p) == r, f"#E != r ({count_E(b,p)} != {r})")

        beta = cube_root_of_unity(p)
        chk(beta != 1 and (beta * beta + beta + 1) % p == 0 and beta != 0,
            "beta not primitive cube root")
        chk((lam * lam + lam + 1) % r == 0, "lambda not Eisenstein mod r")
        chk(lam % r != 0 and lam != 0, "lambda zero mod r")

        # ---- deterministic points ----
        B = find_base_point(b, p, SEED + 1000 * ci)
        chk(B is not None and on_curve(B, p, b), "base point not on curve")
        # distinct non-identity points: P1=[3]B, P2=[5]B, R=[7]B, Q=[11]B
        P1 = scalar_mul(3, B, p, b)
        P2 = scalar_mul(5, B, p, b)
        R = scalar_mul(7, B, p, b)
        Q = scalar_mul(11, B, p, b)
        for name, P in (("P1", P1), ("P2", P2), ("R", R), ("Q", Q)):
            chk(P is not None and on_curve(P, p, b), f"{name} not on curve")
        chk(P1 != P2 and P1 != R and P1 != Q and P2 != R and P2 != Q and R != Q,
            "points not distinct")
        chk(scalar_mul(r, B, p, b) is None, "[r]B != O (order not r)")
        chk(scalar_mul(r - 1, B, p, b) != None, "[r-1]B == O")
        # CM eigenvalue action phi(P) = (beta*x, y) == [lambda]P
        # (lambda is one of the two roots of X^2+X+1 mod r; accept either)
        phiP1 = ((beta * P1[0]) % p, P1[1])
        chk(scalar_mul(lam, P1, p, b) == phiP1 or
            scalar_mul((-lam - 1) % r, P1, p, b) == phiP1,
            "phi(P1) != [lambda]P1 or [lambda^2]P1")

        x1, y1 = P1
        x2, y2 = P2
        xR, yR = R
        x, y = Q

        def millerTan(x1, y1, x, y):
            return (3 * x1 * x1 % p * (x - x1) + 2 * y1 * y1) % p

        def millerChord(x1, y1, x2, y2, x, y):
            return ((y2 - y1) % p * (x - x1) + y1 * (x2 - x1)) % p

        def millerVert(xR, x):
            return (x - xR) % p

        # (1) tangent phi-invariance
        lhs = millerTan(beta * x1 % p, y1, beta * x % p, y)
        rhs = millerTan(x1, y1, x, y)
        checked += 1
        if lhs != rhs:
            violations.append(f"k={k}: tangent phi-invariance")

        # (2a) chord beta-equivariance
        lhs = millerChord(beta * x1 % p, y1, beta * x2 % p, y2, beta * x % p, y)
        rhs = beta * millerChord(x1, y1, x2, y2, x, y) % p
        checked += 1
        if lhs != rhs:
            violations.append(f"k={k}: chord beta-equivariance")

        # (2b) vertical beta-equivariance
        lhs = millerVert(beta * xR % p, beta * x % p)
        rhs = beta * millerVert(xR, x) % p
        checked += 1
        if lhs != rhs:
            violations.append(f"k={k}: vertical beta-equivariance")

        # (3) ratio CM-invariance for beta != 0 (V != 0 by construction: xR != x)
        lhs = millerChord(beta * x1 % p, y1, beta * x2 % p, y2, beta * x % p, y) * inv(millerVert(beta * xR % p, beta * x % p), p) % p
        rhs = millerChord(x1, y1, x2, y2, x, y) * inv(millerVert(xR, x), p) % p
        checked += 1
        if lhs != rhs:
            violations.append(f"k={k}: ratio CM-invariance")
        chk(millerVert(xR, x) % p != 0, "vertical denominator zero")

        # (4a) tangent negation equivariance
        lhs = millerTan(x1, (-y1) % p, x, (-y) % p)
        rhs = millerTan(x1, y1, x, y)
        checked += 1
        if lhs != rhs:
            violations.append(f"k={k}: tangent negation equivariance")

        # (4b) chord negation equivariance (odd)
        lhs = millerChord(x1, (-y1) % p, x2, (-y2) % p, x, (-y) % p)
        rhs = (-millerChord(x1, y1, x2, y2, x, y)) % p
        checked += 1
        if lhs != rhs:
            violations.append(f"k={k}: chord negation equivariance")

        curve_rows.append({
            "k": k, "p": p, "b": b, "r": r, "c": c, "beta": beta, "lam": lam,
            "P1": list(P1), "P2": list(P2), "R": list(R), "Q": list(Q),
            "checks": 6,
        })

    result = {
        "ok": len(violations) == 0,
        "violations": len(violations),
        "checks": checked,
        "curves": len(CURVES),
        "details": curve_rows,
        "violations_list": violations[:20],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if not violations else 1


if __name__ == "__main__":
    raise SystemExit(main())
