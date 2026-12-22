#!/usr/bin/env python3
"""Pure-stdlib verification for T-7310 (ECDLP.R322.H2 numeric companion).

Tests the mod-p^3 canonical r-torsion lift on 12 deterministic non-anomalous
prime-order general short Weierstrass curves (p in [2^14, 2^17], seed 96102).
Complete projective addition uses the Renes-Costello-Batina (2015)
Algorithm 1 (addition) and Algorithm 3 (doubling) formulas over Z/p^3Z.

For each of 50 points per curve (600 total), three distinct Hensel lifts of the
point to Z/p^3Z are formed.  For each lift P_tilde the canonical r-torsion lift
is P_can = [p^2 * ((p^2)^(-1) mod r)] P_tilde.  The script verifies
  (1) [r] P_can = O in E(Z/p^3Z), with X = Z = 0 (mod p^3) and Y a unit mod p,
      so the formal parameter t = -X/Y and its order-1/order-2 jet digits
      psi_1 = (t/p) mod p and psi_2 = (t/p^2) mod p both vanish;
  (2) all three distinct fiber lifts for each point produce the exact same
      P_can in P^2(Z/p^3Z).
"""

import json
import random
import sys
import time

SEED = 96102
P_LO = 1 << 14
P_HI = 1 << 17
NUM_CURVES = 12
POINTS_PER_CURVE = 50
OFFSETS = ((0, 0), (1, 0), (0, 1))  # x -> x0 + u*p + v*p^2, distinct mod p^3


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Deterministic for all n < 2^32 with these bases.
    for a in (2, 3, 5, 7, 11):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not is_prime(n):
        n += 2
    return n


def legendre_table(p):
    """bytearray L with L[a]=1 iff a is a nonzero square mod p."""
    leg = bytearray(p)
    half = (p - 1) // 2
    for i in range(1, half + 1):
        leg[(i * i) % p] = 1
    return leg


def count_points(p, a, b, leg):
    """#E(F_p) for y^2 = x^3 + a*x + b using the precomputed residue table."""
    cnt = 1  # point at infinity
    for x in range(p):
        x2 = (x * x) % p
        rhs = (x2 * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        else:
            cnt += 2 * leg[rhs]
    return cnt


def sqrt_mod_prime(n, p):
    """Tonelli-Shanks square root modulo an odd prime p (n is a QR)."""
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def generate_curves():
    """Deterministically select 12 distinct-p prime-order general curves."""
    rng = random.Random(SEED)
    curves = []
    used_p = set()
    while len(curves) < NUM_CURVES:
        cand = P_LO + rng.randrange(P_HI - P_LO)
        p = next_prime(cand)
        if p > P_HI or p in used_p:
            continue
        leg = legendre_table(p)
        while True:
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = count_points(p, a, b, leg)
            if r != p and is_prime(r):
                curves.append((p, a, b, r))
                used_p.add(p)
                break
    return curves


def generate_points(curves):
    """Generate 50 deterministic points on each curve with the same RNG seed."""
    rng = random.Random(SEED ^ 0x5A5A5A)
    all_points = []
    for (p, a, b, r) in curves:
        pts = []
        seen_x = set()
        while len(pts) < POINTS_PER_CURVE:
            x = rng.randrange(p)
            if x in seen_x:
                continue
            seen_x.add(x)
            rhs = (x * x % p * x + a * x + b) % p
            if rhs == 0 or pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = sqrt_mod_prime(rhs, p)
            if y == 0:
                continue
            if rng.getrandbits(1):
                y = p - y
            pts.append((x, y))
        all_points.append(pts)
    return all_points


# ---------------------------------------------------------------------------
# Renes-Costello-Batina complete projective formulas over Z/M Z
# Curve: Y^2 Z = X^3 + a X Z^2 + b Z^3
# ---------------------------------------------------------------------------

def rcb_add(P, Q, a, b, M):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % M
    t0 = X1 * X2 % M
    t1 = Y1 * Y2 % M
    t2 = Z1 * Z2 % M
    t3 = (X1 + Y1) % M
    t4 = (X2 + Y2) % M
    t3 = t3 * t4 % M
    t4 = (t0 + t1) % M
    t3 = (t3 - t4) % M
    t4 = (X1 + Z1) % M
    t5 = (X2 + Z2) % M
    t4 = t4 * t5 % M
    t5 = (t0 + t2) % M
    t4 = (t4 - t5) % M
    t5 = (Y1 + Z1) % M
    x3 = (Y2 + Z2) % M
    t5 = t5 * x3 % M
    x3 = (t1 + t2) % M
    t5 = (t5 - x3) % M
    z3 = a * t4 % M
    x3 = b3 * t2 % M
    z3 = (x3 + z3) % M
    x3 = (t1 - z3) % M
    z3 = (t1 + z3) % M
    y3 = x3 * z3 % M
    t1 = (t0 + t0) % M
    t1 = (t1 + t0) % M
    t2 = a * t2 % M
    t4 = b3 * t4 % M
    t1 = (t1 + t2) % M
    t2 = (t0 - t2) % M
    t2 = a * t2 % M
    t4 = (t4 + t2) % M
    t0 = t1 * t4 % M
    y3 = (y3 + t0) % M
    t0 = t5 * t4 % M
    x3 = t3 * x3 % M
    x3 = (x3 - t0) % M
    t0 = t3 * t1 % M
    z3 = t5 * z3 % M
    z3 = (z3 + t0) % M
    return (x3, y3, z3)


def rcb_double(P, a, b, M):
    X1, Y1, Z1 = P
    b3 = (3 * b) % M
    t0 = X1 * X1 % M
    t1 = Y1 * Y1 % M
    t2 = Z1 * Z1 % M
    t3 = X1 * Y1 % M
    t3 = (t3 + t3) % M
    z3 = X1 * Z1 % M
    z3 = (z3 + z3) % M
    x3 = a * z3 % M
    y3 = b3 * t2 % M
    y3 = (x3 + y3) % M
    x3 = (t1 - y3) % M
    y3 = (t1 + y3) % M
    y3 = x3 * y3 % M
    x3 = t3 * x3 % M
    z3 = b3 * z3 % M
    t2 = a * t2 % M
    t3 = (t0 - t2) % M
    t3 = a * t3 % M
    t3 = (t3 + z3) % M
    z3 = (t0 + t0) % M
    t0 = (z3 + t0) % M
    t0 = (t0 + t2) % M
    t0 = t0 * t3 % M
    y3 = (y3 + t0) % M
    t2 = Y1 * Z1 % M
    t2 = (t2 + t2) % M
    t0 = t2 * t3 % M
    x3 = (x3 - t0) % M
    z3 = t2 * t1 % M
    z3 = (z3 + z3) % M
    z3 = (z3 + z3) % M
    return (x3, y3, z3)


def scalar_mul(k, P, a, b, M):
    """Binary scalar multiplication [k]P with complete RCB formulas."""
    R = (0, 1 % M, 0)  # identity O = (0:1:0)
    if k == 0:
        return R
    for bit in bin(k)[2:]:
        R = rcb_double(R, a, b, M)
        if bit == '1':
            R = rcb_add(R, P, a, b, M)
    return R


def projective_on_curve(P, a, b, M):
    X, Y, Z = P
    return (Y * Y * Z - (X * X * X + a * X * Z * Z + b * Z * Z * Z)) % M == 0


def normalize_projective(P, M):
    """Normalize a finite projective point (Z a unit) to affine (x,y) mod M."""
    X, Y, Z = P
    invZ = pow(Z % M, -1, M)
    return (X * invZ % M, Y * invZ % M)


def hensel_lift(p, a, b, x0, y0, u, v):
    """Unique lift mod p^3 of (x0,y0) in the specified x-fiber offset."""
    M = p * p * p
    x = (x0 + u * p + v * p * p) % M
    rhs = (x * x % M * x + (a % M) * x + b) % M
    y = y0 % M
    for _ in range(2):
        f = (y * y - rhs) % M
        inv = pow((2 * y) % M, -1, M)
        y = (y - f * inv) % M
    if (y * y - rhs) % M != 0 or y % p != y0 % p:
        raise RuntimeError("Hensel lift failed")
    if y % p == 0:
        raise RuntimeError("unexpected y divisible by p")
    return (x, y, 1 % M)


def main():
    t_start = time.time()
    curves = generate_curves()
    points_by_curve = generate_points(curves)

    canonical_count = 0
    lift_count = 0
    invariance_count = 0
    point_count = 0
    psi_digits_zero = 0
    stats = []

    for ci, ((p, a, b, r), pts) in enumerate(zip(curves, points_by_curve)):
        M = p * p * p
        aM = a % M
        bM = b % M
        # scalar a_k = p^2 * ((p^2)^(-1) mod r), so a_k == 1 mod r and 0 mod p^2.
        inv_p2_r = pow((p * p) % r, -1, r)
        a_k = (p * p) * inv_p2_r
        if a_k % r != 1 or a_k % (p * p) != 0:
            raise RuntimeError("bad canonical scalar")
        curve_ok = 0
        for (x0, y0) in pts:
            ref = None
            for (u, v) in OFFSETS:
                lift = hensel_lift(p, a, b, x0, y0, u, v)
                lift_count += 1
                P_can = scalar_mul(a_k, lift, aM, bM, M)
                if not projective_on_curve(P_can, aM, bM, M):
                    raise RuntimeError("canonical point off curve")
                # Reduction should recover the original F_p point.
                xc, yc = normalize_projective(P_can, M)
                if xc % p != x0 or yc % p != y0:
                    raise RuntimeError("canonical point wrong reduction class")
                if ref is None:
                    ref = (xc, yc)
                elif (xc, yc) != ref:
                    raise RuntimeError("fiber lift invariance failed")
                invariance_count += 1
                # Check [r] P_can == O over Z/p^3Z.
                R = scalar_mul(r, P_can, aM, bM, M)
                Xr, Yr, Zr = R
                if Xr % M != 0 or Zr % M != 0 or Yr % p == 0:
                    raise RuntimeError("r-torsion lift failed")
                if not projective_on_curve(R, aM, bM, M):
                    raise RuntimeError("r-multiple off curve")
                canonical_count += 1
                # Formal parameter t = -X/Y mod p^3 and its jet digits.
                invY = pow(Yr % M, -1, M)
                t = (-Xr * invY) % M
                if t % p != 0:
                    raise RuntimeError("formal parameter not divisible by p")
                psi1 = (t // p) % p
                psi2 = (t // (p * p)) % p
                if psi1 != 0 or psi2 != 0 or t != 0:
                    raise RuntimeError("order-1/order-2 psi jet digit nonzero")
                psi_digits_zero += 1
                curve_ok += 1
            point_count += 1
        stats.append({
            "index": ci,
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "points": POINTS_PER_CURVE,
            "canonical_lifts": curve_ok,
            "same_lifts": curve_ok,
        })

    expected_lifts = NUM_CURVES * POINTS_PER_CURVE * len(OFFSETS)
    expected_points = NUM_CURVES * POINTS_PER_CURVE
    if canonical_count != expected_lifts or lift_count != expected_lifts:
        raise RuntimeError("count mismatch")
    if point_count != expected_points:
        raise RuntimeError("point count mismatch")
    if invariance_count != expected_lifts:
        raise RuntimeError("invariance count mismatch")
    if psi_digits_zero != expected_lifts:
        raise RuntimeError("psi zero count mismatch")
    elapsed = time.time() - t_start
    if elapsed > 60:
        raise RuntimeError("verification too slow")

    # Diagnostics go to stderr; the final stdout line is the compact result.
    sys.stderr.write("curves=%d points=%d lifts=%d canonical=%d invariance=%d elapsed=%.2fs\n" % (
        len(curves), point_count, lift_count,
        canonical_count, invariance_count, elapsed))
    for s in stats:
        sys.stderr.write("curve %(index)d: p=%(p)d a=%(a)d b=%(b)d r=%(r)d points=%(points)d canonical_lifts=%(canonical_lifts)d\n" % s)
    print(json.dumps({"ok": True}))


if __name__ == "__main__":
    main()
