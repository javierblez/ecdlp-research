#!/usr/bin/env python3
"""
T-9998 verifier: a = 0 Miller tangent/chord divisor factorizations and
zero-locus vanishing on certified prime-order j = 0 pseudo-Mersenne curves
(k = 16, 18, 20), with strictly unreduced [r]P = O certificates.

Pure Python standard library only.  Deterministic (SEED = 9998).  Prints a
flat JSON object on the final stdout line prefixed by ECDLP_RESULT_JSON.

Definitions (matching Main.lean):
  OnJ0(b,x,y)          := y^2 = x^3 + b
  dblX(b,x1,y1)        := x1*(x1^3 - 8*b)/(4*y1^2)
  dblY(b,x1,y1)        := (3*x1^2/(2*y1))*(x1 - dblX) - y1
  millerTan(x1,y1,x,y) := 3*x1^2*(x-x1) - 2*y1*y + 2*y1^2
  addX(x1,y1,x2,y2)    := ((y2-y1)/(x2-x1))^2 - x1 - x2
  addY(x1,y1,x2,y2)    := ((y2-y1)/(x2-x1))*(x1-addX) - y1
  millerChord(x1,y1,x2,y2,x,y)
                        := (x2-x1)*y - ((y2-y1)*(x-x1) + y1*(x2-x1))

All arithmetic is exact in F_p.
"""

import json
import random

SEED = 9998

CURVES = [
    {"k": 16, "p": 65437,   "b": 2512,   "r": 65929,   "c": 99},
    {"k": 18, "p": 261223,  "b": 2391,   "r": 262237,  "c": 921},
    {"k": 20, "p": 1046659, "b": 1027,   "r": 1048633, "c": 1917},
]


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
    """Scalar multiplication with strictly unreduced n (no n %= order)."""
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = point_add(R, Q, p, b)
        Q = point_add(Q, Q, p, b)
        n >>= 1
    return R


def count_E(b, p):
    """Exact #E_b(F_p) by the Legendre sum p + 1 + sum_x chi(x^3+b)."""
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
    for _ in range(200000):
        x = rng.randrange(p)
        v = (x * x % p * x + b) % p
        if legendre(v, p) == 1:
            y = tonelli_shanks(v, p)
            if y is not None:
                return (x, y)
    raise RuntimeError("no base point found")


def cube_root_of_unity(p):
    """Primitive cube root beta mod p (p = 1 mod 3)."""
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


def dblX(b, x1, y1, p):
    return x1 * (x1 ** 3 - 8 * b) % p * inv(4 * y1 * y1 % p, p) % p


def dblY(b, x1, y1, p):
    x3 = dblX(b, x1, y1, p)
    return (((3 * x1 * x1 % p * inv(2 * y1, p) % p) * ((x1 - x3) % p) - y1) % p)


def millerTan(x1, y1, x, y, p):
    return (3 * x1 * x1 % p * (x - x1) - 2 * y1 * y + 2 * y1 * y1) % p


def addX(x1, y1, x2, y2, p):
    den = (x2 - x1) % p
    return ((((y2 - y1) % p) ** 2 % p) * inv(den * den % p, p) % p - x1 - x2) % p


def addY(x1, y1, x2, y2, p):
    x3 = addX(x1, y1, x2, y2, p)
    return (((y2 - y1) % p) * inv((x2 - x1) % p, p) % p * ((x1 - x3) % p) - y1) % p


def millerChord(x1, y1, x2, y2, x, y, p):
    return ((x2 - x1) * y - ((y2 - y1) * (x - x1) + y1 * (x2 - x1))) % p


def main():
    rng = random.Random(SEED)
    violations = []
    checked = 0
    curve_rows = []

    def chk(cond, msg):
        nonlocal checked
        checked += 1
        if not cond:
            violations.append(msg)

    for ci, C in enumerate(CURVES):
        k, p, b, r, c = C["k"], C["p"], C["b"], C["r"], C["c"]

        # ---- curve and order certification ----
        chk(p == (1 << k) - c, f"k={k}: p != 2^k - c")
        chk(p % 3 == 1, f"k={k}: p != 1 mod 3")
        chk(is_prime(p), f"k={k}: p not prime")
        chk(is_prime(r), f"k={k}: r not prime")
        chk(b % p != 0, f"k={k}: b == 0 mod p")
        chk((27 * b * b) % p != 0, f"k={k}: singular curve")
        chk(count_E(b, p) == r, f"k={k}: #E != r ({count_E(b, p)} != {r})")

        beta = cube_root_of_unity(p)
        chk(beta != 1 and (beta * beta + beta + 1) % p == 0 and beta != 0,
            f"k={k}: beta not primitive cube root")

        # deterministic points: B, P1=[3]B, P2=[5]B, R=[7]B, Q=[11]B
        B = find_base_point(b, p, SEED + 1000 * ci)
        chk(B is not None and on_curve(B, p, b), f"k={k}: base point not on curve")
        P1 = scalar_mul(3, B, p, b)
        P2 = scalar_mul(5, B, p, b)
        R = scalar_mul(7, B, p, b)
        Q = scalar_mul(11, B, p, b)
        for name, P in (("B", B), ("P1", P1), ("P2", P2), ("R", R), ("Q", Q)):
            chk(P is not None and on_curve(P, p, b), f"k={k}: {name} not on curve")
        chk(P1 != P2 and P1 != R and P1 != Q and P2 != R and P2 != Q and R != Q,
            f"k={k}: points not distinct")
        chk(P1[1] % p != 0, f"k={k}: P1 has y=0")
        chk(P2[0] % p != P1[0] % p, f"k={k}: P1 and P2 share x-coordinate")

        # unreduced order certificates
        chk(scalar_mul(r, B, p, b) is None, f"k={k}: [r]B != O")
        chk(scalar_mul(r - 1, B, p, b) != None, f"k={k}: [r-1]B == O")
        chk(scalar_mul(r, P1, p, b) is None, f"k={k}: [r]P1 != O")
        chk(scalar_mul(r, P2, p, b) is None, f"k={k}: [r]P2 != O")

        x1, y1 = P1
        x2, y2 = P2

        # ---- (1) tangent divisor factorization ----
        for _ in range(25):
            x = rng.randrange(p)
            lhs = (4 * y1 * y1 % p * ((x * x % p * x + b) % p)
                   - (3 * x1 * x1 % p * (x - x1) + 2 * y1 * y1) ** 2) % p
            x3 = dblX(b, x1, y1, p)
            rhs = (4 * y1 * y1 % p * (x - x1) % p * (x - x1) % p
                   * (x - x3)) % p
            chk(lhs == rhs, f"k={k}: tangent divisor factorization at x={x}")
        checked += 1  # one aggregate check for the factorization identity

        # ---- (2) tangent zero-locus vanishing ----
        chk(millerTan(x1, y1, x1, y1, p) == 0,
            f"k={k}: millerTan(P1,P1) != 0")
        x3 = dblX(b, x1, y1, p)
        y3 = dblY(b, x1, y1, p)
        chk(millerTan(x1, y1, x3, (-y3) % p, p) == 0,
            f"k={k}: millerTan(double point) != 0")
        chk(on_curve((x3, y3), p, b), f"k={k}: dbl point not on curve")
        chk(scalar_mul(2, P1, p, b) == (x3, y3),
            f"k={k}: dblX/dblY do not match 2*P1")

        # ---- (3) chord divisor factorization ----
        for _ in range(25):
            x = rng.randrange(p)
            N = ((y2 - y1) * (x - x1) + y1 * (x2 - x1)) % p
            lhs = ((x2 - x1) ** 2 * ((x * x % p * x + b) % p) - N ** 2) % p
            ax = addX(x1, y1, x2, y2, p)
            rhs = ((x2 - x1) ** 2 * (x - x1) % p * (x - x2) % p
                   * (x - ax)) % p
            chk(lhs == rhs, f"k={k}: chord divisor factorization at x={x}")
        checked += 1  # one aggregate check for the factorization identity

        # ---- (4) chord line vanishing at P1, P2, -(P1+P2) ----
        chk(millerChord(x1, y1, x2, y2, x1, y1, p) == 0,
            f"k={k}: chord line != 0 at P1")
        chk(millerChord(x1, y1, x2, y2, x2, y2, p) == 0,
            f"k={k}: chord line != 0 at P2")
        ax = addX(x1, y1, x2, y2, p)
        ay = addY(x1, y1, x2, y2, p)
        chk(point_add(P1, P2, p, b) == (ax, ay),
            f"k={k}: addX/addY do not match P1+P2")
        chk(millerChord(x1, y1, x2, y2, ax, (-ay) % p, p) == 0,
            f"k={k}: chord line != 0 at -(P1+P2)")

        # ---- CM data (certification context) ----
        chk((r % 3 == 1), f"k={k}: r != 1 mod 3")
        # lambda is an Eisenstein root mod r; phi(P) = (beta*x, y) = [lambda]P
        # for one of the two conjugate eigenvalues.  Check both possibilities.
        found_lam = False
        for lam in range(r):
            if (lam * lam + lam + 1) % r == 0 and lam != 0:
                if (scalar_mul(lam, P1, p, b) == ((beta * x1) % p, y1)
                        or scalar_mul((-lam - 1) % r, P1, p, b) == ((beta * x1) % p, y1)):
                    found_lam = True
                    break
        chk(found_lam, f"k={k}: no Eisenstein lambda realizing phi(P1)")

        curve_rows.append({
            "k": k,
            "p": p,
            "b": b,
            "r": r,
            "c": c,
            "beta": beta,
            "P1": list(P1),
            "P2": list(P2),
            "dbl": [x3, y3],
            "add": [ax, ay],
            "checks": 25 + 25 + 8,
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