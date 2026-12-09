"""Verify quotient-map ramification with exact polynomial arithmetic on small models."""

import json
from collections import Counter
from math import gcd


class Polynomial:
    """Univariate polynomial mod p, with coefficients in ascending order."""

    def __init__(self, p, coeffs):
        self.p = p
        self.c = [v % p for v in coeffs]
        while self.c and self.c[-1] == 0:
            self.c.pop()

    @property
    def degree(self):
        return len(self.c) - 1

    def coerce(self, other):
        return other if isinstance(other, Polynomial) else Polynomial(self.p, [other])

    def __add__(self, other):
        other = self.coerce(other)
        c = [0] * max(len(self.c), len(other.c))
        for arr in (self.c, other.c):
            for i, v in enumerate(arr):
                c[i] += v
        return Polynomial(self.p, c)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial(self.p, [-v for v in self.c])

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __mul__(self, other):
        other = self.coerce(other)
        c = [0] * (len(self.c) + len(other.c))
        for i, a in enumerate(self.c):
            for j, b in enumerate(other.c):
                c[i+j] += a*b
        return Polynomial(self.p, c)

    __rmul__ = __mul__

    def __pow__(self, e):
        result = self.coerce(1)
        for _ in range(e):
            result = result*self
        return result

    def value(self, x):
        result = 0
        for a in reversed(self.c):
            result = (result*x+a) % self.p
        return result

    def remainder(self, other):
        c = self.c[:]
        inv = pow(other.c[-1], -1, self.p)
        while len(c) >= len(other.c):
            a, shift = c[-1]*inv, len(c)-len(other.c)
            for j, b in enumerate(other.c):
                c[j+shift] = (c[j+shift]-a*b) % self.p
            while c and c[-1] == 0:
                c.pop()
        return Polynomial(self.p, c)

    def gcd(self, other):
        a, b = self, other
        while b.c:
            a, b = b, a.remainder(b)
        return a


def multiplicities(poly, degree):
    # All tested degrees are below p. Each gcd with the derivative lowers
    # every positive geometric root multiplicity by precisely one.
    counts = Counter()
    if degree > poly.degree:
        counts[degree-poly.degree] = 1  # root at infinity of the binary form
    assert 0 <= poly.degree <= degree < poly.p
    cumulative = []
    while poly.degree > 0:
        derivative = Polynomial(poly.p, [i*a for i, a in enumerate(poly.c) if i])
        next_poly = poly.gcd(derivative)
        cumulative.append(poly.degree-next_poly.degree)
        poly = next_poly
    cumulative.append(0)
    for i, (x, y) in enumerate(zip(cumulative, cumulative[1:]), 1):
        if x > y:
            counts[i] += x-y
    return counts


def quotient_maps(p, b):
    t = Polynomial(p, [0, 1])
    n2, d2 = t*(t-8*b)**3, 64*(t+b)**3
    n3 = (t**3-96*b*t**2+48*b*b*t+64*b**3)**3
    d3 = 729*t**2*(t+4*b)**6
    h = t**2+20*b*t-8*b*b
    psi5 = 32*(t+b)**2*h-27*t*(t+4*b)**3
    num = psi5**2-24*(t+b)*h*(t+4*b)*(psi5-4*h**2)
    def double_after(n, d):
        return n*(n-8*b*d)**3, 64*d*(n+b*d)**3
    return {2:(n2,d2), 3:(n3,d3), 4:double_after(n2,d2),
            5:(t*num**3,psi5**6), 6:double_after(n3,d3)}


def expected(m, target):
    a2, a3 = int(m % 2 == 0), int(m % 3 == 0)
    if target == "infty":
        terms = {1:1, 2:a3, 3:a2, 6:(m*m-1-2*a3-3*a2)//6}
    elif target == "zero":
        terms = {1:1-a3, 3:(m*m-1+a3)//3}
    elif target == "minus_b":
        terms = {1:1-a2, 2:(m*m-1+a2)//2}
    else:
        terms = {1:m*m}
    return Counter({e:n for e, n in terms.items() if n})


def add(P, Q, p):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    X, Y = Q
    if x == X and (y+Y) % p == 0:
        return None
    s = (3*x*x*pow(2*y, -1, p) if P == Q else (Y-y)*pow(X-x,-1,p)) % p
    xx = (s*s-x-X) % p
    return xx, (s*(x-xx)-y) % p


def main():
    maps = fibers = points = permutations = 0
    witness = None
    for p in (43, 61, 67, 73):
        for b in range(1, 7):
            curve = [None] + [(x,y) for x in range(p) for y in range(p)
                             if (y*y-x**3-b) % p == 0]
            for m, (n,d) in quotient_maps(p,b).items():
                degree = m*m
                assert max(n.degree,d.degree) == degree and n.gcd(d).degree == 0
                rh = 0
                for tag, poly in [("infty",d),("zero",n),("minus_b",n+b*d),("other",n-d)]:
                    counts = multiplicities(poly,degree)
                    assert counts == expected(m,tag)
                    assert sum(e*c for e,c in counts.items()) == degree
                    if tag != "other":
                        rh += sum((e-1)*c for e,c in counts.items())
                    fibers += 1
                assert rh == 2*degree-2
                support = set()
                image = set()
                for P in curve:
                    z = None if P is None else pow(P[0],3,p)
                    acc = None
                    for _ in range(m):
                        acc = add(acc,P,p)
                    actual = None if acc is None else pow(acc[0],3,p)
                    denominator = 0 if z is None else d.value(z)
                    predicted = n.value(z)*pow(denominator,-1,p)%p if denominator else None
                    assert predicted == actual
                    support.add(z)
                    image.add(actual)
                    points += 1
                if gcd(m,len(curve)) == 1:
                    assert support == image
                    permutations += 1
                if p == 43 and b == 1 and m == 6:
                    witness = {t:expected(m,t) for t in ("infty","zero","minus_b")}
                maps += 1
    print(json.dumps({"ok":True,"maps":maps,"fiber_histograms":fibers,
                      "point_checks":points,"permutation_checks":permutations,"m6":witness}))


if __name__ == "__main__":
    main()
