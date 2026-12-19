#!/usr/bin/env python3
"""Core engine for T-2085: exact fold resultants, gcd degrees, finite fields. Stdlib only."""
import math

PHI = {
    5: [1, 1, 1, 1, 1],
    7: [1, 1, 1, 1, 1, 1, 1],
    9: [1, 0, 0, 1, 0, 0, 1],
    10: [1, -1, 1, -1, 1],
    11: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    13: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    14: [1, -1, 1, -1, 1, -1, 1],
    15: [1, -1, 0, 1, -1, 1, 0, -1, 1],
    16: [1, 0, 0, 0, 0, 0, 0, 0, 1],
    17: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    18: [1, 0, 0, -1, 0, 0, 1],
    19: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    20: [1, 0, -1, 0, 1, 0, -1, 0, 1],
    21: [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1],
    22: [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
    23: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    24: [1, 0, 0, 0, -1, 0, 0, 0, 1],
    25: [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    26: [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
    27: [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    28: [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1],
    30: [1, 1, 0, -1, -1, -1, 0, 1, 1],
    32: [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    33: [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1],
    36: [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
    38: [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
    40: [1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1],
    42: [1, 1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1, 1],
    44: [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1],
    45: [1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1],
    48: [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
    50: [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1],
}
S_ALL = sorted(PHI)
S3 = [38, 40, 42, 44, 45, 48, 50]


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


P_SMALL = [n for n in range(5, 201) if is_prime(n)]


# ---------------- exact integer resultants ----------------
def _powx_mod_phi(A, maxdeg):
    """Rows X^k mod Phi_A (length d vectors) for k=0..maxdeg."""
    Phi = PHI[A]
    d = len(Phi) - 1
    pows = [[1] + [0] * (d - 1)]
    for _ in range(maxdeg):
        v = pows[-1]
        top = v[d - 1]
        nv = [0] + v[:d - 1]
        if top:
            for i in range(d):
                nv[i] -= top * Phi[i]
        pows.append(nv)
    return pows


def _mul_x_mod(v, Phi):
    d = len(Phi) - 1
    top = v[d - 1]
    nv = [0] + v[:d - 1]
    if top:
        for i in range(d):
            nv[i] -= top * Phi[i]
    return nv


def det_bareiss(M):
    M = [row[:] for row in M]
    n = len(M)
    if n == 0:
        return 1
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = None
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    sw = r
                    break
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            mik = M[i][k]
            rowi = M[i]
            rowk = M[k]
            for j in range(k + 1, n):
                rowi[j] = (rowi[j] * piv - mik * rowk[j]) // prev
        prev = piv
    return sign * M[n - 1][n - 1]


def resultant_from_rem(A, f_rem):
    """Res(Phi_A, f) = Norm_{Q[x]/Phi_A}(f) = det(mult by f_rem)."""
    Phi = PHI[A]
    d = len(Phi) - 1
    cols = []
    cur = list(f_rem)
    for _ in range(d):
        cols.append(cur)
        cur = _mul_x_mod(cur, Phi)
    M = [[cols[j][i] for j in range(d)] for i in range(d)]
    return det_bareiss(M)


def resultants_table(A, pairs=None):
    """Return dict (a,b)->Res(Phi_A, X^b*(X^a+1)+1) for all or given pairs."""
    Phi = PHI[A]
    d = len(Phi) - 1
    maxdeg = 2 * A - 2
    powx = _powx_mod_phi(A, maxdeg)
    if pairs is None:
        pairs = [(a, b) for a in range(A) for b in range(A)]
    out = {}
    e0 = [1] + [0] * (d - 1)
    for (a, b) in pairs:
        pa = powx[a + b]
        pb = powx[b]
        frem = [pa[i] + pb[i] + e0[i] for i in range(d)]
        out[(a, b)] = resultant_from_rem(A, frem)
    return out


def prime_divisors(n):
    n = abs(n)
    out = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.add(n)
    return sorted(out)


def vp(n, p):
    n = abs(n)
    if n == 0:
        return 0
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


# ---------------- polynomial arithmetic over F_p ----------------
def ptrim(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, p):
    n = max(len(a), len(b))
    return ptrim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)], p)


def psub(a, b, p):
    n = max(len(a), len(b))
    return ptrim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)], p)


def prem_general(a, b, p):
    """Remainder a mod b over F_p; b nonzero."""
    a = ptrim(a, p)
    b = ptrim(b, p)
    db = len(b) - 1
    inv = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        c = a[-1] * inv % p
        sh = len(a) - 1 - db
        if c:
            for k in range(db + 1):
                a[sh + k] = (a[sh + k] - c * b[k]) % p
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return a


def pgcd(a, b, p):
    a = ptrim(a, p)
    b = ptrim(b, p)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, prem_general(a, b, p)
    inv = pow(a[-1], p - 2, p)
    return ptrim([x * inv % p for x in a], p)


def gcd_degree(A, p, a, b):
    """deg gcd(Phi_A mod p, X^{a+b}+X^b+1 mod p)."""
    Phi = PHI[A]
    f = [0] * (a + b + 1)
    f[0] = 1
    f[b] += 1
    f[a + b] += 1
    rem = prem_general(f, Phi, p) if len(f) >= len(Phi) else ptrim(f, p)
    g = pgcd(ptrim(Phi, p), rem, p)
    return len(g) - 1


# ---------------- finite field construction ----------------
def pmulmod(a, b, f, p):
    if f is None:
        return [(a[0] * b[0]) % p]
    d = len(f) - 1
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    for i in range(len(r) - 1, d - 1, -1):
        c = r[i] % p
        if c:
            for k in range(d):
                r[i - d + k] = (r[i - d + k] - c * f[k]) % p
    return ptrim(r[:d], p)


def ppowmod(a, e, f, p):
    r = [1]
    b = ptrim(a, p)
    while e > 0:
        if e & 1:
            r = pmulmod(r, b, f, p)
        b = pmulmod(b, b, f, p)
        e >>= 1
    return r


def small_prime_factors(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs


def is_irreducible(f, p):
    d = len(f) - 1
    if d < 1 or f[-1] % p != 1:
        return False
    x = [0, 1]
    if ptrim(ppowmod(x, p ** d, f, p), p) != x:
        return False
    for q in small_prime_factors(d):
        h = psub(ppowmod(x, p ** (d // q), f, p), x, p)
        if pgcd(f, h, p) != [1]:
            return False
    return True


_IRRED = {}


def find_irreducible(d, p):
    if d == 1:
        return None
    key = (d, p)
    if key in _IRRED:
        return _IRRED[key]
    # deterministic lexicographic search; try sparse-ish candidates first for speed
    # family t^d + c1*t + c0 and t^d + c0, then full lexicographic
    # lexicographic enumeration over monic degree-d polynomials with nonzero constant term
    for c0 in range(1, p):
        for rest in range(p ** (d - 1)):
            coeffs = [c0]
            x = rest
            for _ in range(d - 1):
                coeffs.append(x % p)
                x //= p
            f = coeffs + [1]
            if is_irreducible(f, p):
                _IRRED[key] = f
                return f
    raise AssertionError("no irreducible")


def ord_mod(p, A):
    x = p % A
    k = 1
    while x != 1:
        x = (x * p) % A
        k += 1
    return k


def exact_order(g, target, f, p):
    if ppowmod(g, target, f, p) != [1]:
        return False
    for q in small_prime_factors(target):
        if ppowmod(g, target // q, f, p) == [1]:
            return False
    return True


def find_root(target, p, f):
    if target == 1:
        return [1]
    if f is None:
        e = (p - 1) // target
        for x in range(2, p):
            g = [pow(x, e, p)]
            if exact_order(g, target, f, p):
                return g
        raise AssertionError("no root")
    d = len(f) - 1
    N = p ** d - 1
    e = N // target

    def candidates():
        yield [0, 1]
        for c in range(1, p):
            yield [c, 1]
        for deg in range(2, d + 1):
            for rest in range(p ** deg):
                coeffs = []
                x = rest
                for _ in range(deg):
                    coeffs.append(x % p)
                    x //= p
                yield coeffs + [1]

    for h in candidates():
        g = ppowmod(h, e, f, p)
        if exact_order(g, target, f, p):
            return g
    raise AssertionError("no root found")


def fadd(x, y, p):
    n = max(len(x), len(y))
    return ptrim([((x[i] if i < len(x) else 0) + (y[i] if i < len(y) else 0)) % p for i in range(n)], p)


def finv(x, f, p):
    d = 1 if f is None else len(f) - 1
    q = p if d == 1 else p ** d
    return ppowmod(x, q - 2, f, p)


def enum_close3(mu, f, p):
    one = [1]
    zero = [0]
    c3 = []
    A = len(mu)
    for a in range(A):
        u1p1 = fadd(mu[a], one, p)
        for b in range(A):
            if fadd(pmulmod(mu[b], u1p1, f, p), one, p) == zero:
                c3.append((a, b))
    return c3


# ---------------- fast exact close3 enumeration via unique solution u2 = -1/(u1+1) ----------------
def pmul_gen(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return ptrim(r, p)


def pdivmod(a, b, p):
    a = ptrim(a, p)
    b = ptrim(b, p)
    db = len(b) - 1
    invlead = pow(b[-1], p - 2, p)
    if len(a) < len(b):
        return [0], a
    q = [0] * (len(a) - len(b) + 1)
    r = a[:]
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        sh = len(r) - 1 - db
        c = r[-1] * invlead % p
        q[sh] = c
        if c:
            for k in range(db + 1):
                r[sh + k] = (r[sh + k] - c * b[k]) % p
        while len(r) > 1 and r[-1] == 0:
            r.pop()
    return ptrim(q, p), r


def pinvmod(a, f, p):
    """Inverse of a mod irreducible monic f over F_p by extended Euclid (a nonzero)."""
    r0 = ptrim(f, p)
    r1 = ptrim(a, p)
    t0 = [0]
    t1 = [1]
    while not (len(r1) == 1 and r1[0] == 0):
        q, r2 = pdivmod(r0, r1, p)
        r0, r1 = r1, r2
        t0, t1 = t1, psub(t0, pmul_gen(q, t1, p), p)
    invc = pow(r0[0], p - 2, p)
    return ptrim([x * invc % p for x in t0], p)


def close3_fast(mu, f, p):
    """Exact ordered close3 pairs: for each u1 != -1 the unique u2 is -1/(u1+1); test membership in mu."""
    one = [1]
    zero = [0]
    idx = {tuple(v): i for i, v in enumerate(mu)}
    c3 = []
    for a, u1 in enumerate(mu):
        u1p1 = fadd(u1, one, p)
        if u1p1 == zero:
            continue
        inv = pinvmod(u1p1, f, p) if f is not None else [pow(u1p1[0], p - 2, p)]
        # sanity: inv*(u1+1)==1
        if f is None:
            u2 = [(-inv[0]) % p]
        else:
            u2 = ptrim([(-x) % p for x in inv], p)
        b = idx.get(tuple(u2))
        if b is not None:
            assert fadd(pmulmod(u2, u1p1, f, p), one, p) == zero
            c3.append((a, b))
    return c3
