"""Exact trace recurrence and characteristic-five torsion examples, Python 3.9+."""
import json
from itertools import product

P = 5
# F25 = F5[u]/(u^2-2). 2 is a nonsquare modulo 5.
def plus(x, y):
    return ((x[0]+y[0]) % P, (x[1]+y[1]) % P)

def times(x, y):
    a,b = x
    c,d = y
    return ((a*c+2*b*d) % P, (a*d+b*c) % P)

def count(a, b, degree):
    elements = list(product(range(P), range(P) if degree == 2 else range(1)))
    squares = {}
    for y in elements:
        yy = times(y, y)
        squares[yy] = squares.get(yy, 0) + 1
    return 1 + sum(squares.get(plus(plus(times(times(x,x),x), times((a,0),x)), (b,0)), 0)
                   for x in elements)

def extension_order(trace, m):
    old, cur = 2, trace
    for _ in range(1, m):
        old, cur = cur, trace*cur - P*old
    return P**m + 1 - cur

def p_part(n):
    value = 1
    while n % P == 0:
        n //= P
        value *= P
    return value

def ordinary_unit_root(trace, n):
    # The simple nonzero root mod p lifts uniquely one digit at a time.
    root, modulus = trace % P, P
    for _ in range(1, n):
        trial = [root+i*modulus for i in range(P)]
        modulus *= P
        lifts = [x for x in trial if (x*x - trace*x + P) % modulus == 0]
        if len(lifts) != 1:
            raise AssertionError("unit root lift")
        root = lifts[0]
    return root

def run(a, b, expected):
    trace = P + 1 - count(a,b,1)
    if count(a,b,2) != extension_order(trace, 2):
        raise AssertionError("quadratic extension point count")
    rows = {}
    for m in range(1,11):
        size = extension_order(trace, m)
        primary = p_part(size)
        for n in range(1,5):
            modulus = P**n
            if trace % P:
                alpha = ordinary_unit_root(trace, n)
                fixed = sum(pow(alpha,m,modulus)*i % modulus == i for i in range(modulus))
            else:
                fixed = 1
            if fixed != min(primary, modulus):
                raise AssertionError("rational torsion count")
        if m in (1,2,5):
            rows[m] = [size, primary]
    if list(rows.values()) != expected:
        raise AssertionError("example regression")
    return {"a":a,"b":b,"trace":trace,"order_and_primary":rows}

if __name__ == "__main__":
    ordinary = run(3,2,[[5,5],[35,5],[3025,25]])
    supersingular = run(0,1,[[6,1],[36,1],[3126,1]])
    print(json.dumps({"ordinary":ordinary, "supersingular":supersingular,
                      "fixed_count_checks":80, "direct_point_counts":4}, sort_keys=True))

