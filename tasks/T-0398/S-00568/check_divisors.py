"""Verify Picard-class counts by enumerating actual closed points of tiny elliptic curves."""

import json
from itertools import product


def monic_polynomials(p, d):
    for coeff in product(range(p), repeat=d):
        yield list(coeff) + [1]


def divisible(f, h, p):
    remain = list(f)
    for i in range(len(f) - 1, len(h) - 2, -1):
        top = remain[i]
        for j, c in enumerate(h):
            remain[i - len(h) + 1 + j] = (remain[i - len(h) + 1 + j] - top * c) % p
    return not any(remain)


class SmallField:
    def __init__(self, p, d):
        self.p, self.d, self.q = p, d, p**d
        # A reducible monic polynomial has a monic divisor of degree at most d/2.
        candidates = [h for i in range(1, d // 2 + 1) for h in monic_polynomials(p, i)]
        f = next(f for f in monic_polynomials(p, d) if not any(divisible(f, h, p) for h in candidates))
        self.modulus = f[:-1]
        self.powers = [p**i for i in range(d)]
        self.digits = [tuple((a // b) % p for b in self.powers) for a in range(self.q)]
        self.reciprocal = {}

    def encode(self, coeff):
        return sum((c % self.p) * b for c, b in zip(coeff, self.powers))

    def add(self, a, b):
        return self.encode(x + y for x, y in zip(self.digits[a], self.digits[b]))

    def sub(self, a, b):
        return self.encode(x - y for x, y in zip(self.digits[a], self.digits[b]))

    def mul(self, a, b):
        d = self.d
        coeff = [0] * (2*d-1)
        for i, x in enumerate(self.digits[a]):
            for j, y in enumerate(self.digits[b]):
                coeff[i+j] += x*y
        for i in range(2*d-2, d-1, -1):
            for j, c in enumerate(self.modulus):
                coeff[i-d+j] -= coeff[i] * c
        return self.encode(coeff[:d])

    def power(self, a, n):
        value = 1
        while n:
            if n % 2:
                value = self.mul(value, a)
            a = self.mul(a, a)
            n //= 2
        return value

    def inverse(self, a):
        assert a != 0
        if a not in self.reciprocal:
            self.reciprocal[a] = self.power(a, self.q-2)
            assert self.mul(a, self.reciprocal[a]) == 1
        return self.reciprocal[a]


def add_point(f, a, P, Q):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    X, Y = Q
    if x == X:
        if f.add(y, Y) == 0:
            return None
        slope = f.mul(f.add(f.mul(3, f.mul(x,x)), a), f.inverse(f.mul(2, y)))
    else:
        slope = f.mul(f.sub(Y, y), f.inverse(f.sub(X, x)))
    u = f.sub(f.sub(f.mul(slope, slope), x), X)
    return (u, f.sub(f.mul(slope, f.sub(x, u)), y))


def closed_points(p, a, b, d):
    f = SmallField(p, d)
    squares = {}
    for y in range(f.q):
        squares.setdefault(f.mul(y, y), []).append(y)
    remaining = set()
    for x in range(f.q):
        rhs = f.add(f.add(f.mul(f.mul(x, x), x), f.mul(a, x)), b)
        remaining.update((x, y) for y in squares.get(rhs, []))
    frob = [f.power(x, p) for x in range(f.q)]
    classes = [None] if d == 1 else []
    while remaining:
        start = next(iter(remaining))
        point = start
        orbit = []
        while point in remaining:
            remaining.remove(point)
            orbit.append(point)
            point = (frob[point[0]], frob[point[1]])
        assert point == start and d % len(orbit) == 0
        if len(orbit) != d:
            continue
        trace = None
        for point in orbit:
            trace = add_point(f, a, trace, point)
        # An element fixed by Frobenius has only a constant polynomial coefficient.
        assert trace is None or all(x < p for x in trace)
        classes.append(trace)
    return classes


def coefficients(p, N, degree):
    z = [1] + [N * ((p**n-1)//(p-1)) for n in range(1, degree+1)]
    totals, correction = [], []
    for n in range(degree+1):
        totals.append(z[n] - sum(z[j]*totals[n-2*j] for j in range(1,n//2+1)))
        correction.append(int(n == 0) - sum(z[j]*correction[n-2*j] for j in range(1,n//2+1)))
    trace = p+1-N
    U = [1, trace]
    for i in range(2, degree//2):
        U.append(trace*U[-1] - p*U[-2])
    for n in range(1,degree+1):
        assert correction[n] == (0 if n%2 else -N*U[n//2-1])
    return z, totals, correction


def check_curve(p, a, b, degree):
    assert (4*a**3 + 27*b*b) % p
    labels = [closed_points(p,a,b,d) for d in range(1,degree+1)]
    G = labels[0]
    where = {point: i for i, point in enumerate(G)}
    O = where[None]
    N = len(G)
    f = SmallField(p, 1)
    shift = [[where[add_point(f, a, x, y)] for x in G] for y in G]
    double_image = {shift[i][i] for i in range(N)}
    torsion = sum(shift[i][i] == O for i in range(N))
    assert len(double_image)*torsion == N
    effective = [[0]*N for _ in range(degree+1)]
    squarefree = [[0]*N for _ in range(degree+1)]
    effective[0][O] = squarefree[0][O] = 1
    for d, group in enumerate(labels, 1):
        for point in group:
            move = shift[where[point]]
            for array, steps in [(effective, range(d,degree+1)),
                                 (squarefree, range(degree,d-1,-1))]:
                for n in steps:
                    for i, j in enumerate(move):
                        array[n][j] += array[n-d][i]
    z, totals, corr = coefficients(p, N, degree)
    for n in range(1,degree+1):
        assert all(N*v == z[n] for v in effective[n])
        assert sum(squarefree[n]) == totals[n]
        for i,v in enumerate(squarefree[n]):
            assert N*v == totals[n] + corr[n]*(torsion*int(i in double_image)-1)
    return {"p": p, "a": a, "b": b, "order": N, "two_torsion": torsion,
            "closed_points_by_degree": [len(group) for group in labels],
            "positive_degree_class_comparisons": 2*degree*N}


if __name__ == "__main__":
    curves = [(5,0,1,4), (5,1,0,4), (5,1,1,4), (5,1,2,4), (7,0,1,3), (7,3,0,3)]
    rows = [check_curve(*curve) for curve in curves]
    print(json.dumps({"ok": True, "curves": len(rows),
                      "positive_degree_class_comparisons": sum(r["positive_degree_class_comparisons"] for r in rows),
                      "closed_points": sum(sum(r["closed_points_by_degree"]) for r in rows),
                      "details": rows}, separators=(",", ":")))
