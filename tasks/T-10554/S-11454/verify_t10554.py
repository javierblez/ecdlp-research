#!/usr/bin/env python3
"""Deterministic verifier for ECDLP.R1012.H2.

Checks:
  1. Exact polynomial identities over Z modulo beta^2 + beta + 1 = 0 (sympy).
  2. The same identities modulo many primes p = 1 (mod 3) at deterministic points.
  3. Actual x-coordinate phi-equivariance of doubling and chord addition on small
     j=0 curves E_b: y^2 = x^3 + b over F_p.
Only the Python standard library is used for the finite-field computations.
"""
import json
import sympy as sp

B, x, b, x1, x2, y1, y2 = sp.symbols("B x b x1 x2 y1 y2")
MOD = B**2 + B + 1

doubling_lhs = (B * x) * ((B * x) ** 3 - 8 * b)
doubling_rhs = B * x * (x**3 - 8 * b)
den_lhs = 4 * ((B * x) ** 3 + b)
den_rhs = 4 * (x**3 + b)
chord_lhs = (y2 - y1) ** 2 - (B * x1 + B * x2) * (B * x2 - B * x1) ** 2
chord_rhs = B * ((y2 - y1) ** 2 - (x1 + x2) * (x2 - x1) ** 2) * B**2

symbolic_exprs = [
    ("doubling_num", doubling_lhs - doubling_rhs),
    ("doubling_den", den_lhs - den_rhs),
    ("chord_num", chord_lhs - chord_rhs),
    ("beta_cube", B**3 - 1),
]

symbolic_checks = 0
for name, expr in symbolic_exprs:
    rem = sp.rem(sp.expand(expr), MOD, B)
    if sp.simplify(rem) != 0:
        raise AssertionError("symbolic remainder nonzero for %s: %s" % (name, rem))
    symbolic_checks += 1

# Deterministic LCG for reproducible field probes.
class LCG:
    def __init__(self, seed):
        self.s = seed & 0xFFFFFFFF

    def next(self, mod):
        self.s = (1664525 * self.s + 1013904223) & 0xFFFFFFFF
        return self.s % mod

def find_beta(p):
    for t in range(2, p):
        if (t * t + t + 1) % p == 0:
            return t
    raise AssertionError("no primitive cube root for p=%d" % p)

def inv(a, p):
    return pow(a % p, p - 2, p)

primes = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97]
rng = LCG(10554)
modular_checks = 0
for p in primes:
    beta = find_beta(p)
    assert pow(beta, 3, p) == 1 and beta != 1
    for _ in range(40):
        xv = rng.next(p)
        bv = rng.next(p)
        x1v, x2v = rng.next(p), rng.next(p)
        y1v, y2v = rng.next(p), rng.next(p)
        c1 = ((beta * xv) * ((beta * xv) ** 3 - 8 * bv)) % p == (beta * xv * (xv ** 3 - 8 * bv)) % p
        c2 = (4 * ((beta * xv) ** 3 + bv)) % p == (4 * (xv ** 3 + bv)) % p
        c3 = ((y2v - y1v) ** 2 - (beta * x1v + beta * x2v) * (beta * x2v - beta * x1v) ** 2) % p == (
            beta * ((y2v - y1v) ** 2 - (x1v + x2v) * (x2v - x1v) ** 2) * beta ** 2
        ) % p
        if not (c1 and c2 and c3):
            raise AssertionError("modular identity failed for p=%d" % p)
        modular_checks += 3

def curve_affine_points(p, b):
    pts = []
    for xv in range(p):
        rhs = (xv**3 + b) % p
        for yv in range(p):
            if (yv * yv) % p == rhs:
                pts.append((xv, yv))
    return pts

def x_double(xv, bv, p):
    num = xv * (xv**3 - 8 * bv)
    den = 4 * (xv**3 + bv)
    return (num % p) * inv(den, p) % p

def x_add(xa, ya, xb, yb, p):
    dy = (yb - ya) % p
    dx = (xb - xa) % p
    num = (dy * dy - (xa + xb) * dx * dx) % p
    den = (dx * dx) % p
    return num * inv(den, p) % p

curve_doubling = 0
curve_chord = 0
for p in [7, 13, 19, 31, 37, 43]:
    beta = find_beta(p)
    # Choose the first nonzero b with at least four affine points.
    pts = []
    chosen_b = None
    for bv in range(1, p):
        pts = curve_affine_points(p, bv)
        if len(pts) >= 4:
            chosen_b = bv
            break
    assert chosen_b is not None
    bv = chosen_b
    # phi is a bijection on E_b(F_p) because beta^3 = 1.
    for (xv, yv) in pts:
        xphi = beta * xv % p
        assert (yv * yv) % p == (xphi**3 + bv) % p
        if yv != 0:
            lhs = x_double(xphi, bv, p)
            rhs = beta * x_double(xv, bv, p) % p
            if lhs != rhs:
                raise AssertionError("doubling equivariance failed")
            curve_doubling += 1
    # Chord addition for ordered pairs with distinct x-coordinates.
    npts = len(pts)
    for i in range(npts):
        xa, ya = pts[i]
        for j in range(npts):
            if i == j:
                continue
            xb, yb = pts[j]
            if xa == xb:
                continue
            lhs = x_add(beta * xa % p, ya, beta * xb % p, yb, p)
            rhs = beta * x_add(xa, ya, xb, yb, p) % p
            if lhs != rhs:
                raise AssertionError("chord equivariance failed")
            curve_chord += 1

result = {
    "ok": True,
    "symbolic_checks": symbolic_checks,
    "modular_identity_checks": modular_checks,
    "curve_doubling_checks": curve_doubling,
    "curve_chord_checks": curve_chord,
    "primes": primes,
    "seed": 10554,
}
print(json.dumps(result, sort_keys=True))
