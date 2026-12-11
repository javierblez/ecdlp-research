"""Exact polynomial and finite-group checks for representative charts."""
import json
from itertools import product
from math import isqrt
from random import Random


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def clean(values, p):
    values = [v % p for v in values]
    while values and values[-1] == 0:
        values.pop()
    return values


def sub(a, b, p):
    return clean([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
                  for i in range(max(len(a), len(b)))], p)


def mul(a, b, p):
    coeff = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            coeff[i + j] += x * y
    return clean(coeff, p)


def divmod_poly(a, b, p):
    a = clean(a, p)
    quotient = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        quotient[shift] = a[-1] * pow(b[-1], -1, p) % p
        a = sub(a, [0] * shift + [quotient[shift] * v for v in b], p)
    return clean(quotient, p), a


def gcd(a, b, p):
    while b:
        a, b = b, divmod_poly(a, b, p)[1]
    return clean([v * pow(a[-1], -1, p) for v in a], p) if a else []


def power_mod(base, exponent, poly, p):
    result = [1]
    while exponent:
        if exponent % 2:
            result = divmod_poly(mul(result, base, p), poly, p)[1]
        base = divmod_poly(mul(base, base, p), poly, p)[1]
        exponent //= 2
    return result


def exact_chart(chart, p, b):
    a, q, c, d = (clean(part, p) for part in chart)
    assert q and d
    xres = sub(mul(mul(a, a, p), a, p), [0] + mul(mul(q, q, p), q, p), p)
    yres = sub(mul(c, c, p), mul([b, 1], mul(d, d, p), p), p)
    g = gcd(xres, yres, p)
    for base, exp in (([0, 1], (p-1)//3), ([b, 1], (p-1)//2)):
        g = gcd(g, sub(power_mod(base, exp, g, p), [1], p), p)
    # g now divides a squarefree polynomial, so a single quotient removes all poles.
    h, rem = divmod_poly(g, gcd(g, mul(q, d, p), p), p)
    assert not rem and len(h)-1 <= min(len(xres), len(yres)) - 1
    return h


def peval(poly, t, p):
    v = 0
    for coeff in reversed(poly):
        v = (v * t + coeff) % p
    return v


def decode(chart, t, p, b):
    a, q, c, d = (peval(poly, t, p) for poly in chart)
    if not q or not d:
        return False
    x, y = a * pow(q, -1, p) % p, c * pow(d, -1, p) % p
    return pow(x, 3, p) == t and (y*y-t-b) % p == 0


def add(point, other, p):
    if point is None or other is None:
        return other if point is None else point
    x, y = point
    u, v = other
    if x == u and (y+v) % p == 0:
        return None
    s = (3*x*x*pow(2*y, -1, p) if x == u else (v-y)*pow(u-x, -1, p)) % p
    w = (s*s-x-u) % p
    return w, (s*(x-w)-y) % p


def times(n, point, p):
    out = None
    while n:
        if n % 2:
            out = add(out, point, p)
        point = add(point, point, p)
        n //= 2
    return out


def family(k, c, b):
    p = 2**k-c
    assert prime(p) and p % 3 == 1 and p % 8 == 5
    for x in range(1, p):
        h = (x**3+b) % p
        y = pow(h, (p+3)//8, p)
        if y*y % p != h:
            y = y * pow(2, (p-1)//4, p) % p
        if y and y*y % p == h:
            point = (x, y)
            break
    # CM trace candidates only accelerate generation. The final Hasse and
    # exact prime point-order checks independently certify the curve order.
    for v in range(isqrt(4*p//3)+1):
        trace_sq = 4*p - 3*v*v
        u = isqrt(trace_sq)
        if u*u != trace_sq:
            continue
        for trace in (u, -u):
            r = p+1-trace
            if not prime(r) or times(r, point, p) is not None:
                continue
            assert abs(r-p-1) <= isqrt(4*p) and 2*r > p+1+isqrt(4*p)
            return p, r, point
    raise ValueError("No certified prime order in this fixture.")


def line(t0, x0, t1, x1, p):
    slope = (x1-x0)*pow(t1-t0, -1, p) % p
    return [(x0-t0*slope) % p, slope]


def make_block(P, Q, p):
    t0, t1 = pow(P[0],3,p), pow(Q[0],3,p)
    assert t0 != t1
    return (line(t0,P[0],t1,Q[0],p), [1], line(t0,P[1],t1,Q[1],p), [1])


def lcm(a, b, p):
    return mul(divmod_poly(a, gcd(a,b,p),p)[0], b, p)


def run():
    checks = pole_hits = 0
    for p, b in ((7,1),(13,2),(19,5),(31,3)):
        free = {t for t in range(p) if pow(t,(p-1)//3,p)==1 and pow(t+b,(p-1)//2,p)==1}
        inputs = [([u,v],[w,1]) for u,v,w in product(range(3), repeat=3)]
        for xc,yc in product(inputs, repeat=2):
            chart = xc + yc
            poly = exact_chart(chart,p,b)
            actual = {t for t in free if decode(chart,t,p,b)}
            assert {t for t in range(p) if peval(poly,t,p)==0} == actual
            pole_hits += sum(not peval(xc[1],t,p) or not peval(yc[1],t,p) for t in free)
            checks += 1
    rng = Random(104)
    cases = []
    for k,c,b in ((24,3,7),(32,315,13)):
        p,r,P = family(k,c,b)
        beta = next(v for z in range(2,p) if (v := pow(z,(p-1)//3,p)) != 1)
        assert (beta*beta+beta+1)%p == 0 and (r-1)%6 == 0
        pts = {}
        while len(pts)<8:
            n = rng.randrange(1,r)
            Q = times(n,P,p)
            assert Q is not None and (Q[1]**2-Q[0]**3-b)%p == 0
            assert add(times(n-1,P,p),P,p) == Q
            orbit = {(Q[0]*pow(beta,i,p)%p, sign*Q[1]%p)
                     for i in range(3) for sign in (-1,1)}
            assert len(orbit)==6 and len({pow(x,3,p) for x,y in orbit})==1
            pts[pow(Q[0],3,p)] = Q
        values = list(pts.values())
        charts = [make_block(values[i],values[i+1],p) for i in range(0,8,2)]
        # Deliberately introduce a removable pole at a previously valid input.
        bad_t = pow(values[0][0],3,p)
        a,q,y,d = charts[0]
        factor = [(-bad_t)%p, 1]
        charts.append((mul(a,factor,p),mul(q,factor,p),y,d))
        polys = [exact_chart(s,p,b) for s in charts]
        assert peval(polys[0],bad_t,p)==0 and peval(polys[-1],bad_t,p)!=0
        covered = [1]
        for h in polys:
            covered = lcm(covered,h,p)
        count = len(covered)-1
        assert all(peval(covered,t,p)==0 for t in pts)
        assert 8 <= count <= sum(len(h)-1 for h in polys)
        cases.append({"k":k,"p":p,"b":b,"r":r,"free_orbits":(r-1)//6,
                      "chart_union":count,"chart_sizes":[len(h)-1 for h in polys]})
    print(json.dumps({"ok": True,"chart_tests":checks,"pole_incidents":pole_hits,
                      "seed":104,"certified_cases":cases},separators=(",",":")))


if __name__ == "__main__":
    run()
