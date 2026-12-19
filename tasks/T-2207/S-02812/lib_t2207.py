#!/usr/bin/env python3
"""Fresh stdlib finite-field helpers for T-2207 (Field, Rabin irreducible, root of unity)."""
import math, time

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


def prime_factors(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def primes_between(lo, hi):
    return [p for p in range(lo, hi + 1) if is_prime(p)]


def ord_mod(a, m):
    """multiplicative order of a mod m, assuming gcd(a,m)=1 and m>1."""
    x = a % m
    d = 1
    y = x
    while y != 1:
        y = (y * x) % m
        d += 1
    return d


def vp(n, p):
    if n == 0:
        return None
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


# ---------------------------------------------------------------------------
# Polynomial arithmetic over F_p, low-to-high coefficient lists.
# ---------------------------------------------------------------------------
def ptrim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def prem(a, b, p):
    """remainder of a divided by b over F_p; b nonzero."""
    a = [x % p for x in a]
    b = ptrim(b, p)
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db and a:
        coeff = (a[-1] * inv_lc) % p
        shift = len(a) - 1 - db
        if coeff:
            for i in range(db + 1):
                a[shift + i] = (a[shift + i] - coeff * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def pgcd(a, b, p):
    a = ptrim(a, p)
    b = ptrim(b, p)
    while b:
        a, b = b, prem(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [(x * inv) % p for x in a]
    return a


def mul_mod_low(a, b, mod_low, p, d):
    """Multiply two degree<d polynomials modulo monic z^d + mod_low."""
    tmp = [0] * (2 * d - 1)
    for i in range(d):
        ai = a[i]
        if ai:
            for j in range(d):
                bj = b[j]
                if bj:
                    tmp[i + j] += ai * bj
    for k in range(2 * d - 2, d - 1, -1):
        t = tmp[k] % p
        if t:
            off = k - d
            for i in range(d):
                ci = mod_low[i]
                if ci:
                    tmp[off + i] -= t * ci
    return tuple(tmp[i] % p for i in range(d))


def pow_mod_low(a, e, mod_low, p, d):
    one = (1,) + (0,) * (d - 1)
    res = one
    base = a
    while e:
        if e & 1:
            res = mul_mod_low(res, base, mod_low, p, d)
        e >>= 1
        if e:
            base = mul_mod_low(base, base, mod_low, p, d)
    return res


def rabin_irreducible(mod_low, p):
    """Rabin irreducibility test for monic f(z)=z^d + sum mod_low[i] z^i."""
    d = len(mod_low)
    if d == 1:
        return True
    if mod_low[0] % p == 0:
        return False
    x = (0, 1) + (0,) * (d - 2)
    powers = [None] * (d + 1)
    h = x
    for j in range(1, d + 1):
        h = pow_mod_low(h, p, mod_low, p, d)
        powers[j] = h
    if powers[d] != x:
        return False
    for q in prime_factors(d):
        hq = powers[d // q]
        diff = list(hq)
        diff[1] = (diff[1] - 1) % p
        g = pgcd(list(mod_low) + [1], diff, p)
        if len(g) != 1:
            return False
    return True


_IRRED_CACHE = {}


def find_irreducible(p, d):
    """Deterministic search for a monic irreducible degree-d polynomial."""
    if d == 1:
        return tuple()
    key = (p, d)
    if key in _IRRED_CACHE:
        return _IRRED_CACHE[key]
    n = 0
    while True:
        code = n
        c = [0] * d
        for i in range(1, d):
            c[i] = code % p
            code //= p
        c[0] = 1 + (code % (p - 1))
        n += 1
        if rabin_irreducible(tuple(c), p):
            res = tuple(c)
            _IRRED_CACHE[key] = res
            return res


# ---------------------------------------------------------------------------
# Field F_{p^d} = F_p[z]/(z^d + mod_low)
# ---------------------------------------------------------------------------
class Field:
    __slots__ = ("p", "d", "mod_low", "zero", "one", "neg_one")

    def __init__(self, p, d, mod_low):
        self.p = p
        self.d = d
        self.mod_low = tuple(mod_low)
        self.zero = (0,) * d
        self.one = (1,) + (0,) * (d - 1)
        self.neg_one = ((p - 1) % p,) + (0,) * (d - 1)

    def add(self, a, b):
        p = self.p
        return tuple((a[i] + b[i]) % p for i in range(self.d))

    def sub(self, a, b):
        p = self.p
        return tuple((a[i] - b[i]) % p for i in range(self.d))

    def mul(self, a, b):
        p = self.p
        d = self.d
        if d == 1:
            return ((a[0] * b[0]) % p,)
        return mul_mod_low(a, b, self.mod_low, p, d)

    def pow(self, a, e):
        if self.d == 1:
            return (pow(a[0], e, self.p),)
        return pow_mod_low(a, e, self.mod_low, self.p, self.d)

    def scalar(self, c):
        return (c % self.p,) + (0,) * (self.d - 1)


def find_root_of_unity(field, m):
    """Return explicit g of exact order m in field (m=1 -> one)."""
    if m == 1:
        return field.one
    p, d = field.p, field.d
    q = p ** d
    assert (q - 1) % m == 0
    e = (q - 1) // m
    qs = prime_factors(m)

    def attempt(a):
        if a == field.zero:
            return None
        y = field.pow(a, e)
        if y == field.one:
            return None
        for qq in qs:
            if field.pow(y, m // qq) == field.one:
                return None
        # y^m = 1 is guaranteed by construction; assert in caller
        return y

    seen = set()
    if d == 1:
        for a0 in range(2, p):
            a = (a0,)
            if a in seen:
                continue
            seen.add(a)
            y = attempt(a)
            if y is not None:
                return y
        for a0 in range(1, p):
            a = (a0,)
            if a not in seen:
                y = attempt(a)
                if y is not None:
                    return y
    else:
        # First sweep z+c (c=0..p-1), then a deterministic LCG over all tuples.
        for c in range(p):
            a = (c,) + (1,) + (0,) * (d - 2)
            seen.add(a)
            y = attempt(a)
            if y is not None:
                return y
        state = 0x12345678
        while True:
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            code = state
            digits = []
            for _ in range(d):
                digits.append(code % p)
                code //= p
            a = tuple(digits)
            if a in seen or a == field.zero:
                continue
            seen.add(a)
            y = attempt(a)
            if y is not None:
                return y
    raise RuntimeError("no root found")
