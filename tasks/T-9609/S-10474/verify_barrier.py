#!/usr/bin/env python3
"""Python verifier for R1078.H2: negation-equivariance of affine tangent-line doubling.
Verifies: dblX(a,x,-y) = dblX(a,x,y) and dblY(a,x,-y) = -dblY(a,x,y)
for short Weierstrass curve E_{a,b}: y^2 = x^3 + a*x + b
"""
import json
import sys

def dblSlope(a, x, y):
    return (3 * x**2 + a) / (2 * y)

def dblX(a, x, y):
    S = dblSlope(a, x, y)
    return S**2 - 2*x

def dblY(a, x, y):
    S = dblSlope(a, x, y)
    return S * (x - dblX(a, x, y)) - y

def test_negation(a, x, y):
    if 2*y == 0:
        return None  # skip edge case
    dblX_neg_y = dblX(a, x, -y)
    dblX_pos_y = dblX(a, x, y)
    dblY_neg_y = dblY(a, x, -y)
    dblY_pos_y = dblY(a, x, y)
    eq1 = dblX_neg_y == dblX_pos_y
    eq2 = dblY_neg_y == -dblY_pos_y
    return eq1 and eq2

# Test with random values
random_seed = int(sys.argv[1]) if len(sys.argv) > 1 else 42
import random
random.seed(random_seed)

failures = 0
total = 20
for i in range(total):
    a = random.randint(1, 1000)
    x = random.randint(1, 1000)
    y = random.randint(1, 1000)
    result = test_negation(a, x, y)
    if result is None:
        i -= 1  # retry
        continue
    if not result:
        failures += 1
        print(f"FAIL: a={a}, x={x}, y={y}", file=sys.stderr)

output = {"ok": failures == 0}
print(json.dumps(output))
