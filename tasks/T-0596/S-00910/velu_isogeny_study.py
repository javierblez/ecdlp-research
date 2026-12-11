#!/usr/bin/env python3
"""
T-0596: Modular-polynomial isogeny degree, Velu l-isogenies (l in {2,3,5,7,11}),
isogeny-volcano depth, and field-extension transfer cost across ordinary prime-field curves.

Pure Python 3 (stdlib only), completely deterministic.
"""

import json
import math
import random
from collections import Counter, defaultdict

PRIMES_L = (2, 3, 5, 7, 11)


# ---------------------------------------------------------------------------
# Basic Number Theory Utilities
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def kronecker_symbol(d: int, l: int) -> int:
    """Kronecker symbol (d / l) for prime l."""
    if l == 2:
        if d % 2 == 0:
            return 0
        m = d % 8
        return 1 if m in (1, 7) else -1
    return legendre(d, l)


def factor_int(n: int) -> dict:
    """Exact trial-division factorization for positive integers n."""
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def fundamental_discriminant_decomp(delta_pi: int):
    """
    Given negative Frobenius discriminant delta_pi = t^2 - 4*p < 0,
    return (D_K, c) such that delta_pi = c^2 * D_K and D_K is a fundamental
    negative discriminant (either square-free == 1 mod 4, or 4*m with m
    square-free == 2, 3 mod 4).
    """
    assert delta_pi < 0
    fac = factor_int(-delta_pi)
    c = 1
    sqfree = 1
    for q, e in fac.items():
        c *= q ** (e // 2)
        if e % 2 == 1:
            sqfree *= q
    d0 = -sqfree
    if d0 % 4 == 1:
        D_K = d0
    else:
        # Must absorb a factor of 4 into D_K
        assert c % 2 == 0, f"delta_pi={delta_pi} not 0 or 1 mod 4"
        c //= 2
        D_K = 4 * d0
    assert c * c * D_K == delta_pi
    return D_K, c


def valuation(n: int, l: int) -> int:
    if n == 0:
        return 0
    v = 0
    while n % l == 0:
        n //= l
        v += 1
    return v


def mod_sqrt(a: int, p: int):
    """Tonelli-Shanks square root mod odd prime p, or None."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# ---------------------------------------------------------------------------
# Polynomial Arithmetic over F_p (dense lists [c0, c1, ..., cd])
# ---------------------------------------------------------------------------

def poly_trim(a: list, p: int) -> list:
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a: list, b: list, p: int) -> list:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] + b[i]) % p
    return poly_trim(res, p)


def poly_sub(a: list, b: list, p: int) -> list:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] - b[i]) % p
    return poly_trim(res, p)


def poly_mul(a: list, b: list, p: int) -> list:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_scale(a: list, s: int, p: int) -> list:
    s %= p
    if s == 0:
        return []
    return poly_trim([(c * s) % p for c in a], p)


def poly_divmod(a: list, b: list, p: int):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    if not b:
        raise ZeroDivisionError("poly division by zero")
    da = len(a) - 1
    db = len(b) - 1
    if da < db:
        return [], a
    inv_lb = pow(b[-1], -1, p)
    q = [0] * (da - db + 1)
    r = list(a)
    for i in range(da - db, -1, -1):
        coef = (r[i + db] * inv_lb) % p
        q[i] = coef
        if coef:
            for j in range(db + 1):
                r[i + j] = (r[i + j] - coef * b[j]) % p
    return poly_trim(q, p), poly_trim(r, p)


def poly_mod(a: list, m: list, p: int) -> list:
    return poly_divmod(a, m, p)[1]


def poly_monic(a: list, p: int) -> list:
    a = poly_trim(a, p)
    if not a:
        return []
    inv = pow(a[-1], -1, p)
    return [(c * inv) % p for c in a]


def poly_gcd(a: list, b: list, p: int) -> list:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    return poly_monic(a, p)


def poly_powmod(base: list, exp: int, mod: list, p: int) -> list:
    res = [1]
    b = poly_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        exp >>= 1
    return res


def poly_eval(a: list, x: int, p: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def poly_deriv(a: list, p: int) -> list:
    if len(a) <= 1:
        return []
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_distinct_degree_factor(f: list, p: int):
    """
    Distinct-degree factorization of a square-free monic polynomial f in F_p[x].
    Returns list of (d, g_d) where g_d is the product of all irreducible factors of degree d.
    """
    f = poly_monic(f, p)
    res = []
    h = [0, 1]  # x
    d = 1
    while len(f) - 1 >= 2 * d:
        h = poly_powmod(h, p, f, p)
        g = poly_gcd(poly_sub(h, [0, 1], p), f, p)
        if len(g) > 1:
            res.append((d, g))
            f, _ = poly_divmod(f, g, p)
            h = poly_mod(h, f, p)
        d += 1
    if len(f) > 1:
        res.append((len(f) - 1, f))
    return res


def poly_equal_degree_split(f: list, d: int, p: int, rng: random.Random) -> list:
    """Cantor-Zassenhaus equal-degree factorization of monic square-free f of degree k*d over F_p (p odd)."""
    deg = len(f) - 1
    if deg == d:
        return [poly_monic(f, p)]
    factors = [poly_monic(f, p)]
    out = []
    exp = (pow(p, d) - 1) // 2
    while factors:
        cur = factors.pop()
        if len(cur) - 1 == d:
            out.append(cur)
            continue
        while True:
            a = [rng.randrange(p) for _ in range(len(cur) - 1)]
            a = poly_trim(a, p)
            if not a:
                continue
            g = poly_gcd(a, cur, p)
            if 1 < len(g) < len(cur):
                q, _ = poly_divmod(cur, g, p)
                factors.append(poly_monic(g, p))
                factors.append(poly_monic(q, p))
                break
            b = poly_sub(poly_powmod(a, exp, cur, p), [1], p)
            g = poly_gcd(b, cur, p)
            if 1 < len(g) < len(cur):
                q, _ = poly_divmod(cur, g, p)
                factors.append(poly_monic(g, p))
                factors.append(poly_monic(q, p))
                break
    return out


def poly_factor_sqfree(f: list, p: int, seed: int = 12345) -> list:
    """Factor a monic square-free polynomial over F_p into irreducible monic factors."""
    rng = random.Random(seed)
    ddf = poly_distinct_degree_factor(f, p)
    factors = []
    for d, g in ddf:
        factors.extend(poly_equal_degree_split(g, d, p, rng))
    factors.sort(key=lambda poly: (len(poly), poly))
    return factors


def poly_roots_fp(f: list, p: int, seed: int = 12345) -> list:
    """Return sorted list of distinct roots of f in F_p."""
    g = poly_gcd(f, poly_sub(poly_powmod([0, 1], p, f, p), [0, 1], p), p)
    if len(g) <= 1:
        return []
    lin_factors = poly_equal_degree_split(g, 1, p, random.Random(seed))
    roots = sorted((-lf[0]) % p for lf in lin_factors)
    return roots


# ---------------------------------------------------------------------------
# Finite Field Extension F_{p^m} = F_p[u] / (mod_poly(u))
# Used for full (l+1)-isogeny volcano recovery when pi acts as scalar on E[l].
# ---------------------------------------------------------------------------

class ExtField:
    def __init__(self, p: int, mod_poly: list):
        self.p = p
        self.mod = poly_monic(mod_poly, p)
        self.deg = len(self.mod) - 1
        self.q = p ** self.deg

    def zero(self):
        return []

    def one(self):
        return [1]

    def from_fp(self, c: int):
        c %= self.p
        return [c] if c else []

    def add(self, a, b):
        return poly_add(a, b, self.p)

    def sub(self, a, b):
        return poly_sub(a, b, self.p)

    def neg(self, a):
        return poly_scale(a, self.p - 1, self.p)

    def mul(self, a, b):
        return poly_mod(poly_mul(a, b, self.p), self.mod, self.p)

    def pow(self, a, e: int):
        res = [1]
        b = list(a)
        while e > 0:
            if e & 1:
                res = self.mul(res, b)
            b = self.mul(b, b)
            e >>= 1
        return res

    def inv(self, a):
        if not a:
            raise ZeroDivisionError("ExtField inverse of 0")
        # Extended Euclidean algorithm in F_p[u]
        r0, r1 = list(self.mod), list(a)
        t0, t1 = [], [1]
        while r1:
            q, r2 = poly_divmod(r0, r1, self.p)
            r0, r1 = r1, r2
            t0, t1 = t1, poly_sub(t0, poly_mul(q, t1, self.p), self.p)
        assert len(r0) == 1
        inv_c = pow(r0[0], -1, self.p)
        return poly_scale(t0, inv_c, self.p)

    def is_fp(self, a) -> bool:
        return len(a) <= 1

    def to_fp(self, a) -> int:
        assert len(a) <= 1
        return a[0] if a else 0

    def sqrt(self, a, rng: random.Random):
        """Square root in F_q (q odd) via Cipolla/Tonelli-Shanks, or None."""
        if not a:
            return []
        if self.pow(a, (self.q - 1) // 2) != [1]:
            return None
        if self.q % 4 == 3:
            return self.pow(a, (self.q + 1) // 4)
        q_minus = self.q - 1
        s = 0
        while q_minus % 2 == 0:
            q_minus //= 2
            s += 1
        while True:
            z = poly_trim([rng.randrange(self.p) for _ in range(self.deg)], self.p)
            if z and self.pow(z, (self.q - 1) // 2) == [self.p - 1]:
                break
        m = s
        c = self.pow(z, q_minus)
        t = self.pow(a, q_minus)
        r = self.pow(a, (q_minus + 1) // 2)
        while t != [1]:
            i = 1
            tmp = self.mul(t, t)
            while tmp != [1]:
                tmp = self.mul(tmp, tmp)
                i += 1
            b = self.pow(c, 1 << (m - i - 1))
            m = i
            c = self.mul(b, b)
            t = self.mul(t, c)
            r = self.mul(r, b)
        return r


def ec_add_ext(P, Q, a_ext, F: ExtField):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if F.add(y1, y2) == []:
            return None
        # doubling
        num = F.add(F.mul([3 % F.p], F.mul(x1, x1)), a_ext)
        den = F.mul([2 % F.p], y1)
        lam = F.mul(num, F.inv(den))
    else:
        lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
    x3 = F.sub(F.sub(F.mul(lam, lam), x1), x2)
    y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
    return (x3, y3)


def ec_mul_ext(k: int, P, a_ext, F: ExtField):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], F.neg(P[1]))
        k = -k
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add_ext(res, cur, a_ext, F)
        cur = ec_add_ext(cur, cur, a_ext, F)
        k >>= 1
    return res


def find_irreducible_poly(p: int, deg: int, seed: int = 999) -> list:
    rng = random.Random(seed)
    while True:
        f = [rng.randrange(p) for _ in range(deg)] + [1]
        # Check square-free
        if len(poly_gcd(f, poly_deriv(f, p), p)) > 1:
            continue
        ddf = poly_distinct_degree_factor(f, p)
        if len(ddf) == 1 and ddf[0][0] == deg:
            return f


# ---------------------------------------------------------------------------
# Elliptic Curve Arithmetic over F_p
# ---------------------------------------------------------------------------

class CurveFp:
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        disc = (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p
        if disc == 0:
            raise ValueError(f"Singular curve y^2 = x^3 + {a}x + {b} mod {p}")
        self.disc_4a3_27b2 = disc
        self.j = (1728 * 4 * pow(self.a, 3, p) * pow(disc, -1, p)) % p
        self._order = None

    def is_on_curve(self, P) -> bool:
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow(2 * y1 % p, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P):
        if k == 0 or P is None:
            return None
        if k < 0:
            P = self.neg(P)
            k = -k
        res = None
        cur = P
        while k > 0:
            if k & 1:
                res = self.add(res, cur)
            cur = self.add(cur, cur)
            k >>= 1
        return res

    def order(self) -> int:
        if self._order is None:
            p, a, b = self.p, self.a, self.b
            total = 1 + p
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                if rhs != 0:
                    total += 1 if pow(rhs, (p - 1) // 2, p) == 1 else -1
            self._order = total
        return self._order

    def trace(self) -> int:
        return self.p + 1 - self.order()

    def is_ordinary(self) -> bool:
        return self.trace() % self.p != 0

    def frobenius_disc(self) -> int:
        t = self.trace()
        return t * t - 4 * self.p

    def random_point(self, rng: random.Random):
        p, a, b = self.p, self.a, self.b
        while True:
            x = rng.randrange(p)
            rhs = (x * x * x + a * x + b) % p
            y = mod_sqrt(rhs, p)
            if y is not None:
                if rng.randrange(2) == 1:
                    y = (-y) % p
                return (x, y)


# ---------------------------------------------------------------------------
# Reduced Division Polynomials f_n(x) and Multiplication Maps over F_p[x]
# ---------------------------------------------------------------------------

def reduced_division_polys(E: CurveFp, max_n: int) -> list:
    """
    Compute reduced division polynomials f_0..f_{max_n} in F_p[x], where
    psi_n(x,y) = f_n(x) for n odd, psi_n(x,y) = 2*y*f_n(x) for n even.
    """
    p, a, b = E.p, E.a, E.b
    F = [b, a, 0, 1]
    F2_16 = poly_scale(poly_mul(F, F, p), 16, p)

    f = [None] * (max(max_n + 1, 5))
    f[0] = []
    f[1] = [1]
    f[2] = [1]
    f[3] = poly_trim([(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p], p)
    f[4] = poly_trim([
        (-2 * pow(a, 3, p) - 16 * pow(b, 2, p)) % p,
        (-8 * a * b) % p,
        (-10 * a * a) % p,
        (40 * b) % p,
        (10 * a) % p,
        0,
        2 % p,
    ], p)

    for n in range(5, max_n + 1):
        if n % 2 == 1:
            m = n // 2
            f_m3 = poly_mul(poly_mul(f[m], f[m], p), f[m], p)
            f_mp1_3 = poly_mul(poly_mul(f[m + 1], f[m + 1], p), f[m + 1], p)
            t1 = poly_mul(f[m + 2], f_m3, p)
            t2 = poly_mul(f[m - 1], f_mp1_3, p)
            if m % 2 == 0:
                f[n] = poly_sub(poly_mul(F2_16, t1, p), t2, p)
            else:
                f[n] = poly_sub(t1, poly_mul(F2_16, t2, p), p)
        else:
            m = n // 2
            t1 = poly_mul(f[m + 2], poly_mul(f[m - 1], f[m - 1], p), p)
            t2 = poly_mul(f[m - 2], poly_mul(f[m + 1], f[m + 1], p), p)
            f[n] = poly_mul(f[m], poly_sub(t1, t2, p), p)
    return f


def mul_x_rational(E: CurveFp, f: list, k: int):
    """Return (num, den) in F_p[x] such that x([k]P) = num(x) / den(x)."""
    p, a, b = E.p, E.a, E.b
    if k == 1:
        return [0, 1], [1]
    F4 = poly_scale([b, a, 0, 1], 4, p)
    fk2 = poly_mul(f[k], f[k], p)
    prod = poly_mul(f[k - 1], f[k + 1], p)
    if k % 2 == 1:
        num = poly_sub(poly_mul([0, 1], fk2, p), poly_mul(F4, prod, p), p)
        den = fk2
    else:
        den = poly_mul(F4, fk2, p)
        num = poly_sub(poly_mul([0, 1], den, p), prod, p)
    return num, den


def mul_y_ratio_rational(E: CurveFp, f: list, k: int):
    """Return (num, den) in F_p[x] such that y([k]P) / y(P) = num(x) / den(x)."""
    p, a, b = E.p, E.a, E.b
    if k == 1:
        return [1], [1]
    F = [b, a, 0, 1]
    t1 = poly_mul(f[k + 2], poly_mul(f[k - 1], f[k - 1], p), p)
    t2 = poly_mul(f[k - 2], poly_mul(f[k + 1], f[k + 1], p), p)
    num = poly_sub(t1, t2, p)
    fk3 = poly_mul(poly_mul(f[k], f[k], p), f[k], p)
    if k % 2 == 1:
        den = fk3
    else:
        den = poly_mul(poly_scale(poly_mul(F, F, p), 16, p), fk3, p)
    return num, den


# ---------------------------------------------------------------------------
# Exact Rational l-Isogeny Kernel Discovery & Velu / Kohel Evaluation
# ---------------------------------------------------------------------------

def frobenius_eigenvalues_mod_l(t: int, p: int, l: int):
    """Roots of X^2 - t*X + p == 0 (mod l) in {1..l-1}."""
    roots = []
    for lam in range(1, l):
        if (lam * lam - t * lam + p) % l == 0:
            roots.append(lam)
    return roots


def find_all_rational_kernel_polys(E: CurveFp, l: int, f_div=None, seed: int = 2026) -> list:
    """
    Find ALL F_p-rational cyclic l-isogeny kernel polynomials h(x) in F_p[x]
    for prime l in {2, 3, 5, 7, 11}.
    - For l = 2: returns monic linear polynomials [(-x0)%p, 1] for each F_p-root x0 of x^3+ax+b.
    - For odd prime l: returns monic polynomials of degree (l-1)/2 dividing f_l(x).
    """
    p = E.p
    if l == 2:
        F = [E.b, E.a, 0, 1]
        roots = poly_roots_fp(F, p, seed=seed)
        return [[(-r) % p, 1] for r in roots]

    t = E.trace()
    eigs = frobenius_eigenvalues_mod_l(t, p, l)
    if not eigs:
        return []

    if f_div is None:
        f_div = reduced_division_polys(E, l + 2)
    psi_l = poly_monic(f_div[l], p)
    F = [E.b, E.a, 0, 1]
    xp = poly_powmod([0, 1], p, psi_l, p)
    yp_ratio = poly_powmod(F, (p - 1) // 2, psi_l, p)

    d_target = (l - 1) // 2
    kernels = []
    seen = set()

    for lam in eigs:
        k = min(lam, l - lam)
        sign_y = 1 if lam == k else -1
        nx, dx = mul_x_rational(E, f_div, k)
        expr_x = poly_sub(poly_mul(xp, dx, p), nx, p)
        gx = poly_gcd(psi_l, poly_mod(expr_x, psi_l, p), p)
        if len(gx) <= 1:
            continue

        ny, dy = mul_y_ratio_rational(E, f_div, k)
        if sign_y == -1:
            ny = poly_scale(ny, p - 1, p)
        expr_y = poly_sub(poly_mul(poly_mod(yp_ratio, gx, p), poly_mod(dy, gx, p), p),
                          poly_mod(ny, gx, p), p)
        g = poly_gcd(gx, poly_mod(expr_y, gx, p), p)
        deg_g = len(g) - 1

        if deg_g == d_target:
            key = tuple(g)
            if key not in seen:
                seen.add(key)
                kernels.append(g)
        elif deg_g == (l * l - 1) // 2:
            # Scalar Frobenius pi == [lam] on E[l]: ALL l+1 cyclic subgroups are F_p-rational!
            # Recover all l+1 rational kernel polynomials via extension field arithmetic.
            return _recover_all_l_plus_1_kernels(E, l, psi_l, lam, seed=seed)
        elif deg_g == 0:
            continue
        else:
            raise RuntimeError(f"Unexpected eigenspace degree {deg_g} for l={l}, p={p}, a={E.a}, b={E.b}")

    kernels.sort()
    return kernels


def _recover_all_l_plus_1_kernels(E: CurveFp, l: int, psi_l: list, lam: int, seed: int = 2026) -> list:
    """
    When Frobenius acts as scalar [lam] on E[l], all l+1 cyclic subgroups are F_p-rational.
    Find two independent l-torsion points over a small extension F_{p^m} and build all
    l+1 kernel polynomials h_G(x) in F_p[x].
    """
    p = E.p
    # Order of +-lam mod l gives the degree of irreducible factors of psi_l(x).
    ord_x = 1
    cur = lam % l
    while cur not in (1, l - 1):
        cur = (cur * lam) % l
        ord_x += 1
    # Full point order divides 2 * ord_x (specifically ord_l(lam)).
    ord_pt = ord_x if pow(lam, ord_x, l) == 1 else 2 * ord_x

    # Factor psi_l(x) over F_p into irreducible factors of degree ord_x
    irreds = poly_factor_sqfree(psi_l, p, seed=seed)
    assert all(len(ir) - 1 == ord_x for ir in irreds), "Expected uniform factor degree ord_x"

    # Build extension field F_{p^{ord_pt}} where all E[l] points live.
    if ord_pt == 1:
        F = ExtField(p, [0, 1])  # dummy deg-1 field F_p[u]/(u)
        def to_ext(c):
            return [c % p] if (c % p) else []
        a_ext = to_ext(E.a)
        b_ext = to_ext(E.b)
        rng = random.Random(seed + 17)
        xs = [to_ext((-ir[0]) % p) for ir in irreds]
    else:
        mod_poly = find_irreducible_poly(p, ord_pt, seed=seed + l)
        F = ExtField(p, mod_poly)
        a_ext = F.from_fp(E.a)
        b_ext = F.from_fp(E.b)
        rng = random.Random(seed + 17)
        # Find roots of psi_l(x) inside F_{p^{ord_pt}}
        # Actually, we only need ONE root of irreds[0] and ONE root of another irred not in <P1>.
        xs = _roots_in_ext_from_fp_factors(irreds, F, rng)

    # Pick P1 from first x-coordinate
    def lift_x(x_el):
        rhs = F.add(F.add(F.mul(F.mul(x_el, x_el), x_el), F.mul(a_ext, x_el)), b_ext)
        y_el = F.sqrt(rhs, rng)
        assert y_el is not None, "Expected square in F_{p^{ord_pt}}"
        return (x_el, y_el)

    P1 = lift_x(xs[0])
    assert ec_mul_ext(l, P1, a_ext, F) is None

    # Compute x-coords of <P1>
    p1_xs = set()
    cur_pt = P1
    for _ in range(1, l):
        p1_xs.add(tuple(cur_pt[0]))
        cur_pt = ec_add_ext(cur_pt, P1, a_ext, F)

    P2 = None
    for x_el in xs[1:]:
        if tuple(x_el) not in p1_xs:
            P2 = lift_x(x_el)
            assert ec_mul_ext(l, P2, a_ext, F) is None
            break
    assert P2 is not None, "Failed to find second independent l-torsion point"

    # Build the l+1 cyclic subgroups: <P1> and <P2 + c*P1> for c = 0..l-1
    gens = [P1]
    for c in range(l):
        gens.append(ec_add_ext(P2, ec_mul_ext(c, P1, a_ext, F), a_ext, F))

    d = (l - 1) // 2
    kernels = []
    for G in gens:
        # Compute h(x) = prod_{j=1}^d (x - x([j]G)) in F[x], then verify coefficients are in F_p
        poly_ext = [F.one()]
        cur_pt = G
        for _ in range(d):
            rx = cur_pt[0]
            neg_rx = F.neg(rx)
            new_poly = [F.zero()] * (len(poly_ext) + 1)
            for idx, coef in enumerate(poly_ext):
                new_poly[idx] = F.add(new_poly[idx], F.mul(coef, neg_rx))
                new_poly[idx + 1] = F.add(new_poly[idx + 1], coef)
            poly_ext = new_poly
            cur_pt = ec_add_ext(cur_pt, G, a_ext, F)
        h_fp = [F.to_fp(coef) for coef in poly_ext]
        assert len(h_fp) - 1 == d
        kernels.append(h_fp)

    kernels.sort()
    assert len(kernels) == l + 1
    return kernels


def _roots_in_ext_from_fp_factors(irreds: list, F: ExtField, rng: random.Random) -> list:
    """
    Find at least one root in F for each irreducible F_p-polynomial in irreds
    (all of which split completely in F), using Cantor-Zassenhaus over F[X].
    """
    # Represent polynomials in F[X] as lists of ExtField elements
    def fp_poly_to_F(poly):
        return [F.from_fp(c) for c in poly]

    def fpoly_trim(A):
        while A and not A[-1]:
            A.pop()
        return A

    def fpoly_add(A, B):
        n = max(len(A), len(B))
        res = [F.zero()] * n
        for i in range(len(A)):
            res[i] = F.add(res[i], A[i])
        for i in range(len(B)):
            res[i] = F.add(res[i], B[i])
        return fpoly_trim(res)

    def fpoly_sub(A, B):
        n = max(len(A), len(B))
        res = [F.zero()] * n
        for i in range(len(A)):
            res[i] = F.add(res[i], A[i])
        for i in range(len(B)):
            res[i] = F.sub(res[i], B[i])
        return fpoly_trim(res)

    def fpoly_mul(A, B):
        if not A or not B:
            return []
        res = [F.zero()] * (len(A) + len(B) - 1)
        for i, ai in enumerate(A):
            if ai:
                for j, bj in enumerate(B):
                    if bj:
                        res[i + j] = F.add(res[i + j], F.mul(ai, bj))
        return fpoly_trim(res)

    def fpoly_divmod(A, B):
        A = fpoly_trim(list(A))
        B = fpoly_trim(list(B))
        da, db = len(A) - 1, len(B) - 1
        if da < db:
            return [], A
        inv_lb = F.inv(B[-1])
        Q = [F.zero()] * (da - db + 1)
        R = list(A)
        for i in range(da - db, -1, -1):
            coef = F.mul(R[i + db], inv_lb)
            Q[i] = coef
            if coef:
                for j in range(db + 1):
                    R[i + j] = F.sub(R[i + j], F.mul(coef, B[j]))
        return fpoly_trim(Q), fpoly_trim(R)

    def fpoly_monic(A):
        A = fpoly_trim(list(A))
        if not A:
            return []
        inv_l = F.inv(A[-1])
        return [F.mul(c, inv_l) for c in A]

    def fpoly_gcd(A, B):
        A, B = fpoly_trim(list(A)), fpoly_trim(list(B))
        while B:
            _, R = fpoly_divmod(A, B)
            A, B = B, R
        return fpoly_monic(A)

    def fpoly_powmod(base, exp, mod):
        res = [F.one()]
        b = fpoly_divmod(base, mod)[1]
        while exp > 0:
            if exp & 1:
                res = fpoly_divmod(fpoly_mul(res, b), mod)[1]
            b = fpoly_divmod(fpoly_mul(b, b), mod)[1]
            exp >>= 1
        return res

    def one_root(ir_fp):
        cur = fp_poly_to_F(ir_fp)
        exp = (F.q - 1) // 2
        while len(cur) > 2:
            c0 = poly_trim([rng.randrange(F.p) for _ in range(F.deg)], F.p)
            cand = [c0, F.one()]  # X + c0
            g = fpoly_gcd(cand, cur)
            if 1 < len(g) < len(cur):
                cur = g if len(g) <= len(cur) - len(g) + 1 else fpoly_divmod(cur, g)[0]
                continue
            pw = fpoly_sub(fpoly_powmod(cand, exp, cur), [F.one()])
            g = fpoly_gcd(pw, cur)
            if 1 < len(g) < len(cur):
                q, _ = fpoly_divmod(cur, g)
                cur = g if len(g) <= len(q) else q
        return F.neg(cur[0])

    # We only need roots from enough irreds to get 2 independent points!
    roots = []
    for ir in irreds:
        roots.append(one_root(ir))
        if len(roots) >= 4:
            # 4 distinct irreducible factors cover >1 cyclic subgroup whenever l >= 3
            # unless l is large and ord_x=1; if ord_x=1 we need up to (l-1)/2 + 1 = 6
            if len(roots) >= (len(irreds) // 2) + 2 or len(roots) >= 7:
                break
    return roots


class VeluIsogeny:
    """
    Velu / Kohel l-isogeny phi: E -> E' defined by a monic F_p-rational kernel
    polynomial h(x) in F_p[x] (degree 1 for l=2, degree (l-1)/2 for odd prime l).
    """

    def __init__(self, E: CurveFp, l: int, h: list):
        self.E = E
        self.l = l
        self.p = E.p
        self.h = poly_monic(h, self.p)

        p, a, b = E.p, E.a, E.b
        if l == 2:
            assert len(self.h) == 2
            x0 = (-self.h[0]) % p
            self.x0 = x0
            v = (3 * x0 * x0 + a) % p
            w = (x0 * v) % p
            self.v2 = v
            a_prime = (a - 5 * v) % p
            b_prime = (b - 7 * w) % p
            self.codomain = CurveFp(p, a_prime, b_prime)
        else:
            d = (l - 1) // 2
            assert len(self.h) - 1 == d
            # h(x) = x^d - s1*x^{d-1} + s2*x^{d-2} - s3*x^{d-3} + ...
            s1 = (-self.h[d - 1]) % p if d >= 1 else 0
            s2 = self.h[d - 2] % p if d >= 2 else 0
            s3 = (-self.h[d - 3]) % p if d >= 3 else 0
            p1 = s1
            p2 = (s1 * s1 - 2 * s2) % p
            p3 = (s1 * s1 * s1 - 3 * s1 * s2 + 3 * s3) % p
            v = (6 * p2 + 2 * a * d) % p
            w = (10 * p3 + 6 * a * p1 + 4 * b * d) % p
            self.s1 = s1
            self.h1 = poly_deriv(self.h, p)
            self.h2 = poly_deriv(self.h1, p)
            self.h3 = poly_deriv(self.h2, p)
            a_prime = (a - 5 * v) % p
            b_prime = (b - 7 * w) % p
            self.codomain = CurveFp(p, a_prime, b_prime)

    def eval(self, P):
        """Evaluate phi(P) using closed-form kernel-polynomial Velu/Kohel formulas."""
        if P is None:
            return None
        p = self.p
        x, y = P
        if self.l == 2:
            dx = (x - self.x0) % p
            if dx == 0:
                return None
            inv_dx = pow(dx, -1, p)
            inv_dx2 = (inv_dx * inv_dx) % p
            X = (x + self.v2 * inv_dx) % p
            Y = (y * (1 - self.v2 * inv_dx2)) % p
            return (X, Y)

        hv = poly_eval(self.h, x, p)
        if hv == 0:
            return None
        inv_h = pow(hv, -1, p)
        q1 = (poly_eval(self.h1, x, p) * inv_h) % p
        q2 = (poly_eval(self.h2, x, p) * inv_h) % p
        q3 = (poly_eval(self.h3, x, p) * inv_h) % p

        Fx = (x * x * x + self.E.a * x + self.E.b) % p
        dFx = (3 * x * x + self.E.a) % p

        q1_sq_minus_q2 = (q1 * q1 - q2) % p
        X = (self.l * x - 2 * self.s1 - 2 * dFx * q1 + 4 * Fx * q1_sq_minus_q2) % p
        dX = (
            self.l
            - 12 * x * q1
            + 6 * dFx * q1_sq_minus_q2
            + 4 * Fx * (3 * q1 * q2 - 2 * q1 * q1 * q1 - q3)
        ) % p
        Y = (y * dX) % p
        return (X, Y)

    def eval_direct_point_sum(self, P, kernel_half_points: list):
        """
        Direct point-by-point Velu (1971) sum over explicit F_p kernel representatives
        S = {Q_1, ..., Q_{(l-1)/2}} (or {Q_0} for l=2), for cross-checking against
        kernel-polynomial evaluation whenever G subset E(F_p).
        """
        if P is None:
            return None
        p, a = self.p, self.E.a
        x, y = P
        X = x
        Y = y
        for Q in kernel_half_points:
            qx, qy = Q
            dx = (x - qx) % p
            if dx == 0:
                return None
            inv_dx = pow(dx, -1, p)
            inv_dx2 = (inv_dx * inv_dx) % p
            gx = (3 * qx * qx + a) % p
            gy = (2 * qy) % p
            if self.l == 2:
                vQ = gx
                uQ = 0
            else:
                vQ = (2 * gx) % p
                uQ = (gy * gy) % p
            X = (X + vQ * inv_dx + uQ * inv_dx2) % p
            inv_dx3 = (inv_dx2 * inv_dx) % p
            Y = (Y - uQ * 2 * y * inv_dx3 - vQ * y * inv_dx2) % p
        return (X, Y)


# ---------------------------------------------------------------------------
# Classical Modular Polynomials Phi_2(X, Y) and Phi_3(X, Y) (Exact over Z)
# ---------------------------------------------------------------------------

def eval_phi2(X: int, Y: int, p: int) -> int:
    X %= p
    Y %= p
    X2, Y2 = (X * X) % p, (Y * Y) % p
    X3, Y3 = (X2 * X) % p, (Y2 * Y) % p
    val = (
        X3 + Y3
        - X2 * Y2
        + 1488 * (X2 * Y + X * Y2)
        - 162000 * (X2 + Y2)
        + 40773375 * X * Y
        + 8748000000 * (X + Y)
        - 157464000000000
    )
    return val % p


def eval_phi3(X: int, Y: int, p: int) -> int:
    X %= p
    Y %= p
    X2, Y2 = (X * X) % p, (Y * Y) % p
    X3, Y3 = (X2 * X) % p, (Y2 * Y) % p
    X4, Y4 = (X2 * X2) % p, (Y2 * Y2) % p
    val = (
        X4 + Y4
        - X3 * Y3
        + 2232 * (X3 * Y2 + X2 * Y3)
        - 1069956 * (X3 * Y + X * Y3)
        + 36864000 * (X3 + Y3)
        + 2587918086 * X2 * Y2
        + 8900222976000 * (X2 * Y + X * Y2)
        + 452984832000000 * (X2 + Y2)
        - 770845966336000000 * X * Y
        + 1855425871872000000000 * (X + Y)
    )
    return val % p


def phi2_univariate(j0: int, p: int) -> list:
    """Return Phi_2(X, j0) as polynomial in X over F_p."""
    j = j0 % p
    j2 = (j * j) % p
    j3 = (j2 * j) % p
    c0 = (j3 - 162000 * j2 + 8748000000 * j - 157464000000000) % p
    c1 = (1488 * j2 + 40773375 * j + 8748000000) % p
    c2 = (-j2 + 1488 * j - 162000) % p
    c3 = 1 % p
    return poly_trim([c0, c1, c2, c3], p)


def phi3_univariate(j0: int, p: int) -> list:
    """Return Phi_3(X, j0) as polynomial in X over F_p."""
    j = j0 % p
    j2 = (j * j) % p
    j3 = (j2 * j) % p
    j4 = (j2 * j2) % p
    c0 = (j4 + 36864000 * j3 + 452984832000000 * j2 + 1855425871872000000000 * j) % p
    c1 = (-1069956 * j3 + 8900222976000 * j2 - 770845966336000000 * j + 1855425871872000000000) % p
    c2 = (2232 * j3 + 2587918086 * j2 + 8900222976000 * j + 452984832000000) % p
    c3 = (-j3 + 2232 * j2 - 1069956 * j + 36864000) % p
    c4 = 1 % p
    return poly_trim([c0, c1, c2, c3, c4], p)


# ---------------------------------------------------------------------------
# Exact Minimum Extension Degree k_l(E) for l-Isogeny Rationality
# ---------------------------------------------------------------------------

def min_isogeny_extension_degree(t: int, p: int, l: int, num_rational: int) -> int:
    """
    Exact minimum extension degree k >= 1 such that E/F_{p^k} admits an
    F_{p^k}-rational cyclic l-isogeny.
    - If num_rational >= 1: k = 1.
    - If num_rational == 0 (inert case, (delta_pi / l) == -1):
      Frobenius pi has irreducible charpoly X^2 - t*X + p over F_l.
      In F_{l^2} = F_l[u]/(u^2 - t*u + p), u is an eigenvalue of pi, and
      pi^k fixes a line in P^1(F_l) iff u^k in F_l, i.e., k is the projective
      order of u in F_{l^2}^* / F_l^* (which divides l + 1 and is >= 2).
    """
    if num_rational >= 1:
        return 1
    # Compute smallest k >= 2 such that u^k in F_l inside F_l[u] / (u^2 - t*u + p)
    # Represent c0 + c1*u mod (u^2 - t*u + p)
    t_l = t % l
    p_l = p % l
    c0, c1 = 0, 1  # u^1
    for k in range(2, l + 2):
        # (c0 + c1*u)*u = c0*u + c1*(t_l*u - p_l) = (-c1*p_l) + (c0 + c1*t_l)*u
        c0, c1 = (-c1 * p_l) % l, (c0 + c1 * t_l) % l
        if c1 == 0:
            assert (l + 1) % k == 0
            return k
    raise RuntimeError(f"Failed to find projective order for t={t}, p={p}, l={l}")


# ---------------------------------------------------------------------------
# Volcano BFS Exploration via Velu Isogenies
# ---------------------------------------------------------------------------

def explore_l_volcano(E: CurveFp, l: int, max_nodes: int = 80):
    """
    BFS the F_p-rational l-isogeny component containing E (by j-invariant)
    using our Velu implementation. Returns dict with node count, degree histogram,
    and measured empirical depth (distance from floor deg=1 to crater deg=l+1 if present).
    """
    adj = {}
    curves = {E.j: E}
    queue = [E.j]
    visited = {E.j}

    while queue and len(visited) < max_nodes:
        j_cur = queue.pop(0)
        E_cur = curves[j_cur]
        kernels = find_all_rational_kernel_polys(E_cur, l)
        nbrs = []
        for h in kernels:
            iso = VeluIsogeny(E_cur, l, h)
            E_next = iso.codomain
            nbrs.append(E_next.j)
            if E_next.j not in visited and len(visited) < max_nodes:
                visited.add(E_next.j)
                curves[E_next.j] = E_next
                queue.append(E_next.j)
        adj[j_cur] = nbrs

    # Measure shortest distance from any floor node (deg == 1) to crater.
    # For a finite complete volcano component of height h >= 1:
    # - floor nodes have degree 1
    # - internal nodes (if h >= 2) have degree l+1 with non-floor neighbors
    # - crater nodes have degree l+1 and lie on cycles (or form the unique level at max distance from floor)
    degs = {j: len(nbrs) for j, nbrs in adj.items()}
    return {
        "nodes_explored": len(adj),
        "complete": len(queue) == 0,
        "degree_counts": dict(sorted(Counter(degs.values()).items())),
        "adj": adj,
        "curves": curves,
    }


def measure_volcano_depth_from_graph(adj: dict, l: int) -> int:
    """
    Given a complete finite l-volcano adjacency map (j -> list of neighbor j's,
    counting multiplicity), compute its exact volcano height by peeling degree-1 leaves.
    """
    # Build simple graph for leaf peeling (crater edges may form a 1-cycle, 2-cycle, or k-cycle).
    # Each peel removes the floor layer and reduces volcano height by 1!
    if not adj:
        return 0
    # Check if any degree-1 leaf exists (with multiplicity)
    remaining = {u: list(nbrs) for u, nbrs in adj.items()}
    depth = 0
    while True:
        leaves = [u for u, nbrs in remaining.items() if len(nbrs) == 1]
        if not leaves:
            break
        # Special case: a 2-node pair with 1 edge between them (ramified height 0!)
        # If every remaining node is a leaf, that's a single ramified edge (height 0),
        # UNLESS l == 2 and we had a crater of size 2 with no horizontal edges?
        # Wait: for l-volcano height h >= 1:
        # - If D_K splits: crater nodes have 2 horizontal + (l-1) descending = l+1 (if l=2, 2 horiz + 1 desc = 3).
        # - If D_K ramifies: crater has 2 nodes (or 1 self-loop), 1 horizontal + l descending = l+1.
        # - If D_K inert: crater has 1 node (or more in Cl(O_K)), 0 horizontal + (l+1) descending = l+1.
        # So when peeling the floor of an h>=1 volcano:
        # - If the parent of a leaf has degree l+1 >= 3, NOT all nodes are leaves!
        # - After peeling ALL h levels, the crater has degree 0, 1 (ramified pair), or 2 (split cycle).
        if len(leaves) == len(remaining):
            # All remaining nodes have degree 1 -> this is a ramified crater pair (height 0 contribution)
            break
        depth += 1
        leaf_set = set(leaves)
        new_rem = {}
        for u, nbrs in remaining.items():
            if u not in leaf_set:
                new_rem[u] = [v for v in nbrs if v not in leaf_set]
        remaining = new_rem
    return depth


# ---------------------------------------------------------------------------
# Main Experimental Suite
# ---------------------------------------------------------------------------

def generate_primes_in_range(lo: int, hi: int) -> list:
    return [p for p in range(lo, hi + 1) if is_prime(p)]


def run_study():
    rng = random.Random(20261211)

    # -----------------------------------------------------------------------
    # PART 1: Rigorous Velu Isogeny Homomorphism & Cross-Check Suite
    # -----------------------------------------------------------------------
    # Find test curves having rational l-isogenies for each l in {2,3,5,7,11},
    # including BOTH full-rational kernels (G subset E(F_p)) for direct point-sum
    # Velu cross-check AND non-split-point rational kernels (eig != +-1) for Kohel check!
    test_primes = generate_primes_in_range(1009, 2500)
    hom_checks_by_l = {l: 0 for l in PRIMES_L}
    point_sum_crosschecks_by_l = {l: 0 for l in PRIMES_L}
    isogenies_tested_by_l = {l: 0 for l in PRIMES_L}
    phi2_checks = 0
    phi3_checks = 0
    card_checks = 0
    kernel_vanish_checks = 0
    all_checks_ok = True

    # Collect 50 random ordinary curves (general order) + 20 random prime-order curves
    ordinary_curves = []
    seen_curves = set()
    while len(ordinary_curves) < 50:
        p = rng.choice(test_primes)
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        if (p, a, b) in seen_curves:
            continue
        E = CurveFp(p, a, b)
        if not E.is_ordinary():
            continue
        seen_curves.add((p, a, b))
        ordinary_curves.append(E)

    prime_order_primes = generate_primes_in_range(2003, 5000)
    prime_order_curves = []
    while len(prime_order_curves) < 20:
        p = rng.choice(prime_order_primes)
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        if (p, a, b) in seen_curves:
            continue
        E = CurveFp(p, a, b)
        if not E.is_ordinary():
            continue
        if not is_prime(E.order()):
            continue
        seen_curves.add((p, a, b))
        prime_order_curves.append(E)

    # Measurements across the 50 random ordinary curves
    neighbor_dist_ord = {l: Counter() for l in PRIMES_L}
    ext_deg_dist_ord = {l: Counter() for l in PRIMES_L}
    volcano_depth_dist_ord = {l: Counter() for l in PRIMES_L}
    ord_dk_special_hits = {"j0_D_minus3": 0, "j1728_D_minus4": 0}
    ord_abs_dk_ratios = []

    for idx, E in enumerate(ordinary_curves):
        p = E.p
        t = E.trace()
        delta_pi = E.frobenius_disc()
        D_K, c = fundamental_discriminant_decomp(delta_pi)
        ord_abs_dk_ratios.append(abs(D_K) / p)
        if D_K == -3:
            ord_dk_special_hits["j0_D_minus3"] += 1
        if D_K == -4:
            ord_dk_special_hits["j1728_D_minus4"] += 1

        f_div = reduced_division_polys(E, 13)
        # Pre-sample 6 random points on E for homomorphism tests
        pts = [E.random_point(rng) for _ in range(6)]

        for l in PRIMES_L:
            h_volc = valuation(c, l)
            volcano_depth_dist_ord[l][h_volc] += 1

            kernels = find_all_rational_kernel_polys(E, l, f_div=f_div, seed=2026 + idx * 31 + l)
            n_rat = len(kernels)
            neighbor_dist_ord[l][n_rat] += 1

            k_ext = min_isogeny_extension_degree(t, p, l, n_rat)
            ext_deg_dist_ord[l][k_ext] += 1

            # Cross-check Phi_2 and Phi_3 factorization degrees against k_ext and n_rat!
            if l == 2:
                phi2_poly = phi2_univariate(E.j, p)
                # Square-free part for DDF if repeated roots occur at j=0,1728 or double isogeny
                g_sf = poly_divmod(phi2_poly, poly_gcd(phi2_poly, poly_deriv(phi2_poly, p), p), p)[0]
                ddf2 = poly_distinct_degree_factor(g_sf, p)
                min_deg_phi2 = min(d for d, _ in ddf2)
                assert min_deg_phi2 == k_ext, f"Phi_2 min deg {min_deg_phi2} != {k_ext}"
            elif l == 3:
                phi3_poly = phi3_univariate(E.j, p)
                g_sf = poly_divmod(phi3_poly, poly_gcd(phi3_poly, poly_deriv(phi3_poly, p), p), p)[0]
                ddf3 = poly_distinct_degree_factor(g_sf, p)
                min_deg_phi3 = min(d for d, _ in ddf3)
                assert min_deg_phi3 == k_ext, f"Phi_3 min deg {min_deg_phi3} != {k_ext}"

            # Evaluate Velu isogeny and verify homomorphism + cardinality + modular polynomial
            for h in kernels:
                iso = VeluIsogeny(E, l, h)
                E_prime = iso.codomain
                isogenies_tested_by_l[l] += 1

                # Verify Tate cardinality preservation
                if E_prime.order() != E.order():
                    all_checks_ok = False
                    raise AssertionError("Cardinality mismatch under Velu isogeny!")
                card_checks += 1

                # Verify modular polynomial vanishing for l=2,3
                if l == 2:
                    assert eval_phi2(E.j, E_prime.j, p) == 0
                    phi2_checks += 1
                elif l == 3:
                    assert eval_phi3(E.j, E_prime.j, p) == 0
                    phi3_checks += 1

                # Verify homomorphism on pairs of points
                for i in range(len(pts) - 1):
                    P1, P2 = pts[i], pts[i + 1]
                    S = E.add(P1, P2)
                    phi_P1 = iso.eval(P1)
                    phi_P2 = iso.eval(P2)
                    phi_S = iso.eval(S)
                    assert E_prime.is_on_curve(phi_P1)
                    assert E_prime.is_on_curve(phi_P2)
                    assert E_prime.is_on_curve(phi_S)
                    if E_prime.add(phi_P1, phi_P2) != phi_S:
                        all_checks_ok = False
                        raise AssertionError(f"Homomorphism failed for l={l}!")
                    hom_checks_by_l[l] += 1

                # Check if all kernel x-coords are in F_p -> cross-check direct point-sum Velu!
                roots_h = poly_roots_fp(h, p, seed=777 + idx)
                if len(roots_h) == len(h) - 1:
                    ker_pts = []
                    all_y_rat = True
                    for rx in roots_h:
                        rhs = (rx * rx * rx + E.a * rx + E.b) % p
                        ry = mod_sqrt(rhs, p)
                        if ry is None:
                            all_y_rat = False
                            break
                        ker_pts.append((rx, ry))
                        # Verify kernel point maps to O
                        assert iso.eval((rx, ry)) is None
                        kernel_vanish_checks += 1
                    if all_y_rat:
                        for P in pts[:3]:
                            v1 = iso.eval(P)
                            v2 = iso.eval_direct_point_sum(P, ker_pts)
                            if v1 != v2:
                                all_checks_ok = False
                                raise AssertionError(f"Direct vs kernel-poly Velu mismatch for l={l}")
                            point_sum_crosschecks_by_l[l] += 1

    # Measurements across the 20 random prime-order ordinary curves
    neighbor_dist_po = {l: Counter() for l in PRIMES_L}
    ext_deg_dist_po = {l: Counter() for l in PRIMES_L}
    volcano_depth_dist_po = {l: Counter() for l in PRIMES_L}
    po_dk_special_hits = {"j0_D_minus3": 0, "j1728_D_minus4": 0}
    po_abs_dk_ratios = []

    for idx, E in enumerate(prime_order_curves):
        p = E.p
        t = E.trace()
        delta_pi = E.frobenius_disc()
        D_K, c = fundamental_discriminant_decomp(delta_pi)
        po_abs_dk_ratios.append(abs(D_K) / p)
        if D_K == -3:
            po_dk_special_hits["j0_D_minus3"] += 1
        if D_K == -4:
            po_dk_special_hits["j1728_D_minus4"] += 1

        f_div = reduced_division_polys(E, 13)
        for l in PRIMES_L:
            h_volc = valuation(c, l)
            volcano_depth_dist_po[l][h_volc] += 1
            kernels = find_all_rational_kernel_polys(E, l, f_div=f_div, seed=5000 + idx * 31 + l)
            n_rat = len(kernels)
            neighbor_dist_po[l][n_rat] += 1
            k_ext = min_isogeny_extension_degree(t, p, l, n_rat)
            ext_deg_dist_po[l][k_ext] += 1
            # On prime-order curves (r > 3):
            # - l=2 MUST have 0 rational isogenies and k_2 == 3 (since t odd => Delta_pi == 5 mod 8)
            # - l=3 NEVER has 2 rational isogenies (since 3 nmid r => (Delta_pi / 3) != +1),
            #   and whenever p == 2 mod 3, l=3 MUST have 0 rational isogenies!
            if l == 2:
                assert n_rat == 0 and k_ext == 3
            if l == 3:
                assert n_rat != 2
                if p % 3 == 2:
                    assert n_rat == 0

    # -----------------------------------------------------------------------
    # PART 2: Targeted Multi-Level Volcano & CM Special-j Reachability Controls
    # -----------------------------------------------------------------------
    # Positive control A: CM curve with D_K = -3 (p == 1 mod 3) and volcano height h_2 = 2
    # Construct curve from j = 0 (y^2 = x^3 + 1) over a prime p = 1 mod 3 where 4p = t^2 + 3*c^2 with 4 | c!
    # Search for smallest p > 500 with p == 1 mod 3 and E0: y^2=x^3+1 having v_2(c) == 2 (and v_3(c) >= 1).
    cm_controls = []

    # Find j=0 crater curve with v_2(c) == 2
    for p in generate_primes_in_range(503, 3000):
        if p % 3 != 1:
            continue
        E0 = CurveFp(p, 0, 1)
        D_K, c = fundamental_discriminant_decomp(E0.frobenius_disc())
        if D_K == -3 and valuation(c, 2) == 2:
            volc = explore_l_volcano(E0, 2, max_nodes=60)
            emp_depth = measure_volcano_depth_from_graph(volc["adj"], 2)
            assert volc["complete"] and emp_depth == 2
            # Pick a floor curve (deg 1) and verify shortest Velu path to j=0 has exact length 2!
            floor_js = [j for j, nbrs in volc["adj"].items() if len(nbrs) == 1]
            # BFS distance from floor_js[0] to j=0
            dist = {floor_js[0]: 0}
            q = [floor_js[0]]
            while q:
                u = q.pop(0)
                for v in volc["adj"][u]:
                    if v not in dist:
                        dist[v] = dist[u] + 1
                        q.append(v)
            assert dist[0] == 2
            # Also verify homomorphism on the floor -> mid -> crater chain!
            E_floor = volc["curves"][floor_js[0]]
            k1 = find_all_rational_kernel_polys(E_floor, 2)
            assert len(k1) == 1
            iso1 = VeluIsogeny(E_floor, 2, k1[0])
            E_mid = iso1.codomain
            # Ascend to j=0 among the 3 neighbors of E_mid
            E_top = None
            for h2 in find_all_rational_kernel_polys(E_mid, 2):
                cand = VeluIsogeny(E_mid, 2, h2).codomain
                if cand.j == 0:
                    E_top = cand
                    break
            assert E_top is not None and E_top.j == 0 and E_top.order() == E_floor.order()
            cm_controls.append({
                "family": "j=0 (D_K=-3)",
                "p": p,
                "crater_j": 0,
                "floor_j": floor_js[0],
                "l": 2,
                "c": c,
                "theoretical_depth": valuation(c, 2),
                "empirical_volcano_depth": emp_depth,
                "velu_steps_floor_to_special_j": dist[0],
                "nodes_in_volcano": volc["nodes_explored"],
                "degree_counts": volc["degree_counts"],
            })
            break

    # Find j=1728 crater curve with v_3(c) == 2 (and D_K = -4)
    for p in generate_primes_in_range(503, 5000):
        if p % 4 != 1:
            continue
        E0 = CurveFp(p, 1, 0)
        D_K, c = fundamental_discriminant_decomp(E0.frobenius_disc())
        if D_K == -4 and valuation(c, 3) == 2:
            volc = explore_l_volcano(E0, 3, max_nodes=80)
            emp_depth = measure_volcano_depth_from_graph(volc["adj"], 3)
            assert volc["complete"] and emp_depth == 2
            floor_js = [j for j, nbrs in volc["adj"].items() if len(nbrs) == 1]
            dist = {floor_js[0]: 0}
            q = [floor_js[0]]
            while q:
                u = q.pop(0)
                for v in volc["adj"][u]:
                    if v not in dist:
                        dist[v] = dist[u] + 1
                        q.append(v)
            assert dist[1728 % p] == 2
            cm_controls.append({
                "family": "j=1728 (D_K=-4)",
                "p": p,
                "crater_j": 1728 % p,
                "floor_j": floor_js[0],
                "l": 3,
                "c": c,
                "theoretical_depth": valuation(c, 3),
                "empirical_volcano_depth": emp_depth,
                "velu_steps_floor_to_special_j": dist[1728 % p],
                "nodes_in_volcano": volc["nodes_explored"],
                "degree_counts": volc["degree_counts"],
            })
            break

    # Also test a height-3 2-volcano on a general (non-special) ordinary curve!
    volcano_height3_check = None
    for p in generate_primes_in_range(1009, 3000):
        for a in range(1, 25):
            b = 1
            if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                continue
            E = CurveFp(p, a, b)
            if not E.is_ordinary():
                continue
            D_K, c = fundamental_discriminant_decomp(E.frobenius_disc())
            if D_K not in (-3, -4) and valuation(c, 2) == 3:
                volc = explore_l_volcano(E, 2, max_nodes=120)
                if volc["complete"]:
                    emp_depth = measure_volcano_depth_from_graph(volc["adj"], 2)
                    assert emp_depth == 3
                    volcano_height3_check = {
                        "p": p, "a": a, "b": b, "j": E.j, "D_K": D_K, "c": c,
                        "l": 2, "theoretical_depth": 3, "empirical_depth": emp_depth,
                        "nodes": volc["nodes_explored"],
                        "degree_counts": volc["degree_counts"],
                    }
                    break
        if volcano_height3_check is not None:
            break
    assert volcano_height3_check is not None

    # Ensure we also tested direct point-sum Velu on every l in {2,3,5,7,11}
    # (For l=7 or 11, random curves might have lambda != +-1; add 1 targeted curve per l if needed.)
    for l in PRIMES_L:
        if point_sum_crosschecks_by_l[l] > 0:
            continue
        # Search for an ordinary curve with l | #E(F_p) (so eigenvalue lambda = 1 exists -> full F_p kernel!)
        found = False
        for p in generate_primes_in_range(1009, 3000):
            if p == l:
                continue
            for a in range(1, 30):
                b = 1
                if (4 * pow(a, 3, p) + 27) % p == 0:
                    continue
                E = CurveFp(p, a, b)
                if not E.is_ordinary() or E.order() % l != 0:
                    continue
                f_div = reduced_division_polys(E, l + 2)
                kernels = find_all_rational_kernel_polys(E, l, f_div=f_div, seed=9000 + l)
                for h in kernels:
                    roots_h = poly_roots_fp(h, p, seed=9100 + l)
                    if len(roots_h) == len(h) - 1:
                        ker_pts = []
                        ok_y = True
                        for rx in roots_h:
                            ry = mod_sqrt((rx * rx * rx + E.a * rx + E.b) % p, p)
                            if ry is None:
                                ok_y = False
                                break
                            ker_pts.append((rx, ry))
                        if ok_y:
                            iso = VeluIsogeny(E, l, h)
                            for rx, ry in ker_pts:
                                assert iso.eval((rx, ry)) is None
                                kernel_vanish_checks += 1
                            for _ in range(5):
                                P = E.random_point(rng)
                                assert iso.eval(P) == iso.eval_direct_point_sum(P, ker_pts)
                                point_sum_crosschecks_by_l[l] += 1
                            # Also verify homomorphism on 5 pairs
                            pts = [E.random_point(rng) for _ in range(6)]
                            for i in range(5):
                                assert iso.codomain.add(iso.eval(pts[i]), iso.eval(pts[i + 1])) == iso.eval(E.add(pts[i], pts[i + 1]))
                                hom_checks_by_l[l] += 1
                            isogenies_tested_by_l[l] += 1
                            found = True
                            break
                if found:
                    break
            if found:
                break
        assert found, f"Could not find full F_p kernel for l={l}"

    # Print human-readable summary tables
    print("=== T-0596 Velu Isogeny & Extension-Cost Study ===")
    print(f"Ordinary curves sampled: {len(ordinary_curves)} (primes 1009..2477)")
    print(f"Prime-order curves sampled: {len(prime_order_curves)} (primes 2003..4999)")
    print(f"Total Velu isogenies constructed & cardinality-verified: {sum(isogenies_tested_by_l.values())}")
    print(f"Homomorphism checks by l: {hom_checks_by_l}")
    print(f"Direct point-sum vs kernel-poly cross-checks by l: {point_sum_crosschecks_by_l}")
    print(f"Modular polynomial checks: Phi_2={phi2_checks}, Phi_3={phi3_checks}")
    print(f"Kernel vanishing checks: {kernel_vanish_checks}")
    print()
    print("--- 50 Random Ordinary Curves: Rational l-Isogeny Neighbor Distribution ---")
    for l in PRIMES_L:
        d = dict(sorted(neighbor_dist_ord[l].items()))
        ed = dict(sorted(ext_deg_dist_ord[l].items()))
        vd = dict(sorted(volcano_depth_dist_ord[l].items()))
        mean_k = sum(k * cnt for k, cnt in ed.items()) / len(ordinary_curves)
        print(f"l={l:2d}: neighbors={d} | min_ext_deg k_l={ed} (mean={mean_k:.2f}) | volcano_depth h_l={vd}")
    print()
    print("--- 20 Random Prime-Order Curves: Rational l-Isogeny Neighbor Distribution ---")
    for l in PRIMES_L:
        d = dict(sorted(neighbor_dist_po[l].items()))
        ed = dict(sorted(ext_deg_dist_po[l].items()))
        vd = dict(sorted(volcano_depth_dist_po[l].items()))
        mean_k = sum(k * cnt for k, cnt in ed.items()) / len(prime_order_curves)
        print(f"l={l:2d}: neighbors={d} | min_ext_deg k_l={ed} (mean={mean_k:.2f}) | volcano_depth h_l={vd}")
    print()
    print(f"Special-j reachability (D_K in {{-3,-4}}) on 50 random ordinary curves: {ord_dk_special_hits}")
    print(f"Special-j reachability (D_K in {{-3,-4}}) on 20 prime-order curves:    {po_dk_special_hits}")
    print(f"Median |D_K|/p: ordinary={sorted(ord_abs_dk_ratios)[25]:.3f}, prime-order={sorted(po_abs_dk_ratios)[10]:.3f}")
    print(f"CM positive controls: {cm_controls}")
    print(f"Height-3 volcano control: {volcano_height3_check}")

    result = {
        "ok": all_checks_ok,
        "primes_l": list(PRIMES_L),
        "num_ordinary_curves": len(ordinary_curves),
        "num_prime_order_curves": len(prime_order_curves),
        "total_velu_isogenies_tested": sum(isogenies_tested_by_l.values()),
        "total_homomorphism_checks": sum(hom_checks_by_l.values()),
        "all_l_direct_point_sum_crosschecked": all(point_sum_crosschecks_by_l[l] > 0 for l in PRIMES_L),
        "phi2_checks": phi2_checks,
        "phi3_checks": phi3_checks,
        "ordinary_special_j_reachable_count": ord_dk_special_hits["j0_D_minus3"] + ord_dk_special_hits["j1728_D_minus4"],
        "prime_order_special_j_reachable_count": po_dk_special_hits["j0_D_minus3"] + po_dk_special_hits["j1728_D_minus4"],
        "prime_order_l2_always_inert_k3": (
            neighbor_dist_po[2].get(0, 0) == len(prime_order_curves)
            and ext_deg_dist_po[2].get(3, 0) == len(prime_order_curves)
        ),
        "prime_order_l3_never_split": neighbor_dist_po[3].get(2, 0) == 0,
        "cm_j0_volcano_depth_match": cm_controls[0]["empirical_volcano_depth"] == cm_controls[0]["theoretical_depth"] == 2,
        "cm_j1728_volcano_depth_match": cm_controls[1]["empirical_volcano_depth"] == cm_controls[1]["theoretical_depth"] == 2,
        "general_height3_volcano_match": volcano_height3_check["empirical_depth"] == 3,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    run_study()
