#!/usr/bin/env python3
"""Verify Semaev S_3 discriminant factorization and related theorems."""

import sys
import json
import sympy as sp

# Define symbols
x1, x2, x3, a, b = sp.symbols('x1 x2 x3 a b')
y1, y2 = sp.symbols('y1 y2')

# Curve equations: y1^2 = x1^3 + a*x1 + b, y2^2 = x2^3 + a*x2 + b
curve1 = sp.Eq(y1**2, x1**3 + a*x1 + b)
curve2 = sp.Eq(y2**2, x2**3 + a*x2 + b)

# Define the polynomial coefficients
A2 = (x1 - x2)**2
A1 = -2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)
A0 = (x1 * x2 - a)**2 - 4 * b * (x1 + x2)

# Discriminant with respect to x3
disc = A1**2 - 4 * A2 * A0

# Right-hand side of Theorem 1
rhs = 16 * (x1**3 + a * x1 + b) * (x2**3 + a * x2 + b)

# Verification results
all_pass = True

# Verify Theorem 1: discriminant_factorization
print("=== Theorem 1: Exact discriminant factorization ===")
diff = sp.simplify(disc - rhs)
if diff == 0:
    print("PASS: disc = rhs")
else:
    print("FAIL: disc != rhs")
    all_pass = False

# Verify Theorem 1 identity: disc = 16*(x1^3+a*x1+b)*(x2^3+a*x2+b)
print("\n=== Theorem 1 identity check ===")
lhs_expanded = sp.expand(disc)
rhs_expanded = sp.expand(16 * (x1**3 + a * x1 + b) * (x2**3 + a * x2 + b))
if sp.simplify(disc - rhs_expanded) == 0:
    print("PASS: disc = 16*(x1^3+a*x1+b)*(x2^3+a*x2+b)")
else:
    print("FAIL: disc != 16*(x1^3+a*x1+b)*(x2^3+a*x2+b)")
    all_pass = False

# Verify Theorem 3: S3 splitting on curve points
print("\n=== Theorem 3: Exact two-root splitting on curve points ===")
# Define x_+ and x_-
x_plus = ((y2 - y1) / (x2 - x1))**2 - x1 - x2
x_minus = ((-y2 - y1) / (x2 - x1))**2 - x1 - x2

# Substitute curve equations: y1^2 = x1^3 + a*x1 + b, y2^2 = x2^3 + a*x2 + b
# Substitute y1^2 and y2^2 in the expanded forms
# RHS: (x1 - x2)^2 * (x3 - x_+) * (x3 - x_-)
rhs_s3 = (x1 - x2)**2 * (x3 - x_plus) * (x3 - x_minus)
# Expand and substitute curve equations
rhs_expanded = sp.expand(rhs_s3)
# Substitute y1^2 and y2^2
curve_subs = {y1**2: x1**3 + a*x1 + b, y2**2: x2**3 + a*x2 + b}
rhs_substituted = rhs_expanded.subs(curve_subs)
rhs_simplified = sp.simplify(rhs_substituted)

# LHS: A2*x3^2 + A1*x3 + A0
lhs_s3 = A2 * x3**2 + A1 * x3 + A0
lhs_expanded = sp.expand(lhs_s3)
lhs_substituted = lhs_expanded.subs(curve_subs)
lhs_simplified = sp.simplify(lhs_substituted)

print(f"RHS simplified: {rhs_simplified}")
print(f"LHS simplified: {lhs_simplified}")

if rhs_simplified == lhs_simplified:
    print("PASS: S3 = (x1-x2)^2*(x3-x_+)*(x3-x_-) on curve points")
else:
    print("FAIL: S3 != (x1-x2)^2*(x3-x_+)*(x3-x_-) on curve points")
    all_pass = False

# Output result
result = {"ok": all_pass}
print(json.dumps(result))