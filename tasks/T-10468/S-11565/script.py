#!/usr/bin/env python3
"""Verification script for task T-10468.

Independent pure-Python-3 (standard library only) verification of the
Smart-type formal-group residue cocycle obstruction and scalar
pseudorandomness on the twelve deterministic non-anomalous prime-order
curves E/F_p : y^2 = x^3 + a*x + b with a = 1.

For each p in {101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157}
the minimal b >= 1 with 4*a^3 + 27*b^2 != 0 mod p and r = |E(F_p)| prime
with r != p is used.  The generator P0 is the point of minimal x and then
minimal y.  Hensel lifts of Q = n*P0 to Z/p^2 are used to define

    L(Q) = t([r] * lift(Q)) / p mod p,

where t is the formal-group local parameter t = -X*Y^-1 of the point
[r]*lift(Q) in E_1(Z/p^2).  The script checks, for every curve:

  * exact prime order r = |E(F_p)| != p, P0 of order r;
  * Hensel lift validity for every n = 1..r-1 (lift on the curve mod p^2,
    y tilde congruent to y mod p, x preserved);
  * odd symmetry L(-P) = -L(P) mod p for all r-1 affine points;
  * the exact cocycle identity
    L(P+Q) - L(P) - L(Q) = r * t(c)/p mod p
    with c = lift(P+Q) - lift(P) - lift(Q) in E_1(Z/p^2),
    over 200 deterministic non-canceling pairs per curve;
  * the scalar pseudorandomity thresholds |z_lin| <= 3.5 per curve,
    pooled Stouffer |Z_lin| <= 2.5 and M_p <= 4.5 per curve.

The only arithmetic over Z/p^2 used is addition of points whose x
coordinates differ mod p (unit denominators) and the E_1 sum formula
for pairs U, V with U = -V mod p.  The script prints exactly one JSON
object on the final stdout line.
"""

import cmath
import json
import math

A_CONST = 1
PS = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
PAIRS_PER_CURVE = 200
Z_LIN_LIMIT = 3.5
Z_POOLED_LIMIT = 2.5
M_P_LIMIT = 4.5


# --------------------------------------------------------------- number theory

def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(x, p):
    v = pow(x % p, (p - 1) // 2, p)
    if v == p - 1:
        return -1
    return v


def curve_order(p, b):
    total = 1  # point at infinity
    for x in range(p):
        fx = (x * x * x + A_CONST * x + b) % p
        total += 1 + legendre(fx, p)
    return total


def find_curve(p):
    """Minimal b >= 1 with nonsingular curve and prime order r != p."""
    b = 1
    while True:
        if (4 * A_CONST ** 3 + 27 * b * b) % p != 0:
            r = curve_order(p, b)
            if r != p and is_prime(r):
                return b, r
        b += 1


def inv_mod(u, m):
    return pow(u % m, -1, m)


# ------------------------------------------------------------- F_p arithmetic

def add_fp(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A_CONST) * inv_mod(2 * y1, p) % p
    else:
        lam = ((y2 - y1) % p) * inv_mod((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul_fp(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = add_fp(R, Q, p)
        Q = add_fp(Q, Q, p)
        k >>= 1
    return R


# --------------------------------------------------------- Z/p^2 primitives

def lift_y(x, y, b, p, p2):
    """Hensel lift y~ of y (y~ = y mod p) with y~^2 = x^3 + a*x + b mod p^2."""
    fx = (x * x * x + A_CONST * x + b) % p2
    c = ((fx - y * y) // p) % p * inv_mod(2 * y % p, p) % p
    return (y + c * p) % p2


def add_good(P, Q, p, p2):
    """P + Q over Z/p^2, valid when x_P != x_Q mod p (unit denominators)."""
    x1, y1 = P
    x2, y2 = Q
    lam = ((y2 - y1) % p2) * inv_mod((x2 - x1) % p2, p2) % p2
    x3 = (lam * lam - x1 - x2) % p2
    y3 = (lam * (x1 - x3) - y1) % p2
    return (x3, y3)


def dbl_good(P, p, p2):
    """2P over Z/p^2, valid when 2*y is a unit mod p."""
    x, y = P
    lam = ((3 * x * x + A_CONST) % p2) * inv_mod(2 * y % p2, p2) % p2
    x3 = (lam * lam - 2 * x) % p2
    y3 = (lam * (x - x3) - y) % p2
    return (x3, y3)


def t_over_p_e1(U, V, p, p2):
    """t(U+V)/p mod p for U, V in E(Z/p^2) with U = -V mod p (so U+V is in
    E_1(Z/p^2)).  Preconditions: x_U = x_V mod p, y_U = -y_V mod p,
    y_U mod p != 0."""
    xU, yU = U
    xV, yV = V
    if (xU - xV) % p != 0:
        raise ValueError("E_1 precondition violated: x mismatch mod p")
    if (yU + yV) % p != 0:
        raise ValueError("E_1 precondition violated: y mismatch mod p")
    ybar = yU % p
    if ybar == 0:
        raise ValueError("E_1 precondition violated: y bar is zero")
    d = (xV - xU) % p2
    if d % p != 0:
        raise ValueError("E_1 precondition violated: x difference not divisible by p")
    du = (d // p) % p
    return du * inv_mod(2 * ybar, p) % p


# ------------------------------------------------------------------- curves

def curve_points(p, b):
    pts = []
    for x in range(p):
        rhs = (x * x * x + A_CONST * x + b) % p
        for y in range(p):
            if (y * y - rhs) % p == 0:
                pts.append((x, y))
    pts.sort()
    return pts


# ---------------------------------------------------------------- statistics

def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        raise ValueError("degenerate correlation input")
    return sxy / math.sqrt(sxx * syy)


def max_character_sum(L, p, r):
    """M_p = max over c in 1..p-1 of |(r-1)^-1/2 * sum_k exp(2 pi i c L(k)/p)|."""
    best = 0.0
    root = math.sqrt(r - 1)
    for c in range(1, p):
        s = 0j
        for k in range(1, r):
            s += cmath.exp(2j * math.pi * c * L[k] / p)
        mag = abs(s) / root
        if mag > best:
            best = mag
    return best


# ---------------------------------------------------------------- per curve

def compute_curve(p):
    b, r = find_curve(p)
    p2 = p * p
    pts = curve_points(p, b)
    if not pts:
        raise ValueError("no affine points")
    P0 = pts[0]

    # certify exact order r of P0 and that r is prime
    if not (is_prime(r) and r != p):
        raise ValueError("curve order is not a prime different from p")
    if mul_fp(r, P0, p) is not None:
        raise ValueError("P0 does not have order r")
    for k in range(1, r):
        if mul_fp(k, P0, p) is None:
            raise ValueError("order r is not prime")

    # Hensel lifts of n*P0 for n = 1..r-1
    lift = {}
    for n in range(1, r):
        x, y = mul_fp(n, P0, p)
        ys = lift_y(x, y, b, p, p2)
        # lift validity: on the curve mod p^2 and congruent to y mod p
        if (ys * ys - (x * x * x + A_CONST * x + b)) % p2 != 0:
            raise ValueError("lift is not on the curve mod p^2")
        if ys % p != y % p:
            raise ValueError("lift y is not congruent to y mod p")
        lift[n] = (x, ys)

    # L[n] = t([r] * lift(n*P0)) / p mod p
    L = [0] * (r + 1)
    for n in range(1, r):
        base = lift[n]
        M = base  # 1 * lift
        for j in range(2, r):
            if j == 2:
                M = dbl_good(M, p, p2)
            else:
                M = add_good(M, base, p, p2)
        # M = (r-1) * lift(n*P0); M + base = [r] * lift(n*P0) lies in E_1
        if (M[0] - base[0]) % p != 0:
            raise ValueError("E_1 precondition violated (x) in L computation")
        if (M[1] + base[1]) % p != 0:
            raise ValueError("E_1 precondition violated (y) in L computation")
        if M[1] % p == 0:
            raise ValueError("E_1 precondition violated (y bar) in L computation")
        L[n] = t_over_p_e1(M, base, p, p2)

    # odd symmetry over all r-1 affine points
    sym_viol = sum(1 for n in range(1, r) if L[r - n] != (-L[n]) % p)

    # deterministic non-canceling pairs (i, j)
    pairs = []
    i = 1
    guard = 0
    while len(pairs) < PAIRS_PER_CURVE and guard < 20 * r:
        i += 1
        ii = i % r
        j = (3 * i + 7) % r
        if ii != 0 and j != 0 and j != ii and (ii + j) % r != 0:
            pairs.append((ii, j))
        guard += 1
    if len(pairs) < PAIRS_PER_CURVE:
        raise ValueError("could not build %d pairs" % PAIRS_PER_CURVE)

    cocyc_viol = 0
    for (i, j) in pairs:
        m = (i + j) % r
        S = add_good(lift[i], lift[j], p, p2)
        cU = lift[m]
        cV = (S[0], (-S[1]) % p2)
        tc = t_over_p_e1(cU, cV, p, p2)
        lhs = (L[m] - L[i] - L[j]) % p
        rhs = (r * tc) % p
        if lhs != rhs:
            cocyc_viol += 1

    # scalar pseudorandomity statistics
    half = (r - 1) // 2
    ks = list(range(1, half + 1))
    ys = [L[k] for k in ks]
    rho = pearson(ks, ys)
    z_lin = rho * math.sqrt(half - 2)
    M_p = max_character_sum(L, p, r)

    return {
        "p": p,
        "b": b,
        "r": r,
        "P0": P0,
        "half": half,
        "z_lin": z_lin,
        "M_p": M_p,
        "symmetry_violations": sym_viol,
        "cocycle_violations": cocyc_viol,
        "pairs_checked": len(pairs),
    }


# -------------------------------------------------------------------- main

def main():
    curves = [compute_curve(p) for p in PS]
    m = len(curves)
    z_vals = [c["z_lin"] for c in curves]
    pooled_z = sum(z_vals) / math.sqrt(m)
    max_abs_z = max(abs(z) for z in z_vals)
    max_M = max(c["M_p"] for c in curves)
    total_sym = sum(c["symmetry_violations"] for c in curves)
    total_cyc = sum(c["cocycle_violations"] for c in curves)

    checks = {
        "symmetry_zero_violations": total_sym == 0,
        "cocycle_zero_violations": total_cyc == 0,
        "per_curve_abs_z_lin_le_3_5": all(abs(c["z_lin"]) <= Z_LIN_LIMIT for c in curves),
        "pooled_abs_Z_lin_le_2_5": abs(pooled_z) <= Z_POOLED_LIMIT,
        "per_curve_M_p_le_4_5": all(c["M_p"] <= M_P_LIMIT for c in curves),
    }
    ok = all(checks.values())

    out = {
        "ok": ok,
        "task": "T-10468",
        "curves": curves,
        "pooled": {
            "Z_lin": pooled_z,
            "max_abs_z_lin": max_abs_z,
            "max_M_p": max_M,
        },
        "total_symmetry_violations": total_sym,
        "total_cocycle_violations": total_cyc,
        "pairs_total": sum(c["pairs_checked"] for c in curves),
        "checks": checks,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
