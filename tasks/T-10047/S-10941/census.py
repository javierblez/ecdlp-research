#!/usr/bin/env python3
"""Deterministic pure-stdlib census of arbitrary-p j=0 curves.

For every prime p in PRIMES (arbitrary primes, including p = 1009 and p = 4003,
each with p = 1 mod 3 so a primitive cube root beta exists in F_p), the script
locates the first b with #E_b(F_p) = r prime, r > 3 and r = 1 mod 6, and then
certifies, using only the Python standard library, from scratch:

  * the curve E_b: y^2 = x^3 + b over F_p (j = 0) has exactly r points,
  * r is prime, r > 3 and r = 1 mod 6,
  * beta is a primitive cube root of unity mod p (beta^2 + beta + 1 = 0, beta^3 = 1, beta != 1),
  * P is a generator (order r) of the cyclic group E(F_p),
  * phi(x, y) = (beta*x, y) acts on every point as scalar multiplication by m,
  * m^2 + m + 1 = 0 mod r, m != 1 and m^3 = 1 mod r,
  * every nonzero G6 = <phi, -1> orbit has size 6, so the quotient size is (r-1)/6,
  * the companion matrix of x^2 + x + 1 is not scalar mod r.

The final stdout line is "ECDLP_RESULT_JSON: {...}" with ok = true and violations = 0.
"""
import json
import sys

PRIMES = [7, 13, 1009, 4003]

violations = []


def fail(msg):
    violations.append(msg)


# ------------------------------------------------------------------ number theory

def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def legendre(f, p):
    f %= p
    if f == 0:
        return 0
    return 1 if pow(f, (p - 1) // 2, p) == 1 else -1


def point_count(p, b):
    """Exact #E(F_p) for E_b: y^2 = x^3 + b (a = 0, b != 0)."""
    s = 0
    for x in range(p):
        s += legendre((x * x % p * x + b) % p, p)
    return 1 + p + s


def find_beta(p):
    for x in range(p):
        if (x * x + x + 1) % p == 0:
            return x
    return None


def tonelli(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m = i
        c = bb * bb % p
        t = t * c % p
        r = r * bb % p
    return r


# ----------------------------------------------------------------- curve algebra

def ec_add(P, Q, p, b):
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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, b):
    R = None
    while n:
        if n & 1:
            R = ec_add(R, P, p, b)
        P = ec_add(P, P, p, b)
        n >>= 1
    return R


def on_curve(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + b)) % p == 0


def phi_of(Q, beta, p):
    if Q is None:
        return None
    return ((beta * Q[0]) % p, Q[1])


def enumerate_affine(p, b):
    """All affine points of E_b: y^2 = x^3 + b, in x order."""
    pts = []
    for x in range(p):
        f = (x * x % p * x + b) % p
        if f == 0:
            pts.append((x, 0))
        elif legendre(f, p) == 1:
            y = tonelli(f, p)
            if y is not None:
                pts.append((x, y))
                pts.append((x, (-y) % p))
    return pts


def find_curve(p):
    """First b (1 <= b < p) with #E_b(F_p) = r prime, r > 3 and r = 1 mod 6."""
    for b in range(1, p):
        N = point_count(p, b)
        if is_prime(N) and N > 3 and N % 6 == 1:
            return b, N
    return None


# ------------------------------------------------------------------- per prime

def certify_prime(p):
    if p % 3 != 1:
        fail("prime %d is not 1 mod 3, no primitive cube root beta" % p)
        return None
    found = find_curve(p)
    if found is None:
        fail("no b with #E_b(F_p) prime, > 3 and 1 mod 6 found for p=%d" % p)
        return None
    b, r = found
    rec = {"p": p, "b": b, "r": r, "r_mod_6": r % 6, "beta": None, "m": None}
    if not (is_prime(r) and r > 3 and r % 6 == 1):
        fail("r=%d fails prime/>3/1 mod 6" % r)
        return None
    if point_count(p, b) != r:
        fail("point count for b=%d is not r=%d" % (b, r))
        return None
    beta = find_beta(p)
    if beta is None:
        fail("no primitive cube root of unity mod %d" % p)
        return None
    if (beta * beta + beta + 1) % p != 0:
        fail("beta^2 + beta + 1 != 0 mod %d" % p)
    if pow(beta, 3, p) != 1:
        fail("beta^3 != 1 mod %d" % p)
    if beta == 1:
        fail("beta == 1")
    rec["beta"] = beta
    # enumerate all affine points independently of the cyclic-group construction
    aff = enumerate_affine(p, b)
    if len(aff) + 1 != r:
        fail("enumerated affine point count is %d, expected %d" % (len(aff), r - 1))
        return None
    for Q in aff:
        if not on_curve(Q, p, b):
            fail("enumerated point %s is not on the curve" % (Q,))
            return None
    # generator P and the multiples pts[k] = [k]P
    P = aff[0]
    if ec_mul(r, P, p, b) is not None:
        fail("r*P != O for the first enumerated point (not a generator)")
        return None
    pts = [None] * r
    for k in range(1, r):
        pts[k] = ec_add(pts[k - 1], P, p, b)
    if set(pts[1:]) != set(aff):
        fail("the multiples of P do not reproduce the enumerated point set")
        return None
    # phi acts as scalar m on every point
    phiP = phi_of(P, beta, p)
    if phiP is None or not on_curve(phiP, p, b):
        fail("phi(P) is not a curve point")
        return None
    m = None
    for k in range(r):
        if pts[k] == phiP:
            m = k
            break
    if m is None:
        fail("phi(P) is not [m]P for any m in Z/rZ")
        return None
    rec["m"] = m
    if (m * m + m + 1) % r != 0:
        fail("m^2 + m + 1 != 0 mod r")
    if m == 1:
        fail("m == 1")
    if pow(m, 3, r) != 1:
        fail("m^3 != 1 mod r")
    for k in range(r):
        if phi_of(pts[k], beta, p) != pts[(m * k) % r]:
            fail("phi is not scalar m at pts[%d]" % k)
            break
    if phiP == P:
        fail("phi is the identity on P")
    # G6 = <phi, -1> orbits of the nonzero points
    S = set()
    for s in (1, m, (m * m) % r):
        S.add(s)
        S.add((-s) % r)
    if len(S) != 6:
        fail("G6 has %d distinct scalars mod %d" % (len(S), r))
        return None
    if (r - 1) % 6 != 0:
        fail("r-1 is not divisible by 6")
        return None
    covered = set()
    for k in range(1, r):
        orb = set(pts[(s * k) % r] for s in S)
        if len(orb) != 6:
            fail("orbit of pts[%d] has size %d, expected 6" % (k, len(orb)))
            return None
        covered |= orb
    if covered != set(aff):
        fail("G6 orbits do not partition the nonzero points")
        return None
    # companion matrix of x^2 + x + 1 is not scalar mod r
    M = ((0, (r - 1) % r), (1, (r - 1) % r))
    tr = (M[0][0] + M[1][1]) % r
    det = (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % r
    if (tr * tr - 4 * det) % r != (-3) % r:
        fail("companion matrix discriminant is not -3 mod r")
    # M = [[0, -1], [1, -1]]: trace = -1, determinant = 1, characteristic polynomial x^2 + x + 1.
    non_scalar = (M[0][1] != 0) or (M[1][0] != 0)
    if not non_scalar:
        fail("companion matrix is scalar mod r")
    rec["checks"] = [
        "point count = r, r prime, r > 3, r = 1 mod 6",
        "beta^2 + beta + 1 = 0, beta^3 = 1, beta != 1",
        "P has order r (r*P = O, P != O)",
        "phi acts as scalar m on all r points",
        "m^2 + m + 1 = 0 mod r and m != 1",
        "every nonzero G6 orbit has size 6; quotient size (r-1)/6 = %d" % ((r - 1) // 6),
        "companion matrix of x^2 + x + 1 is non-scalar mod r",
    ]
    return rec


def main():
    curves = []
    for p in PRIMES:
        rec = certify_prime(p)
        if rec is not None:
            curves.append(rec)
    result = {
        "ok": len(violations) == 0,
        "violations": len(violations),
        "primes": PRIMES,
        "curves": curves,
        "checks": [
            "all certified curves have prime r > 3 and r = 1 mod 6",
            "every certified curve has m^2 + m + 1 = 0 mod r and m != 1",
            "every nonzero G6 orbit has size 6 with quotient (r-1)/6",
        ],
        "violations_detail": violations[:10],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if not violations else 1


if __name__ == "__main__":
    sys.exit(main())
