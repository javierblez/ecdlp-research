#!/usr/bin/env python3
"""Pure-stdlib verification of the Velu 3-isogeny phi: E_b -> E_{-27b}.

On E_b: y^2 = x^3 + b with p = 1 mod 3, phi(x, y) =
((x^3 + 4b)/x^2, y(x^3 - 8b)/x^3).  We verify that phi(P) lies on
E_{-27b}: y^2 = x^3 - 27b and that phi(P + Q) = phi(P) + phi(Q)
for 100 random point pairs on secp256k1 (b = 7) and on 15 deterministic
generated prime-order j = 0 curves.
"""
import json
import random

# ---------- modular arithmetic ----------

def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1

def sqrt_mod(a, p):
    """Tonelli-Shanks square root for odd prime p; returns None if non-residue."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # factor p - 1 = q * 2^s with q odd
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r

# ---------- elliptic curve arithmetic for y^2 = x^3 + b ----------

def ec_add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        # tangent slope for y^2 = x^3 + b: m = 3*x1^2 / (2*y1)
        m = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def on_curve(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0

def random_point(rng, p, b):
    while True:
        x = rng.randrange(1, p)
        rhs = (pow(x, 3, p) + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            if rng.randrange(2):
                y = (-y) % p
            return (x, y)

def point_count(p, b):
    total = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            total += 1
        elif legendre(rhs, p) == 1:
            total += 2
    return total

# ---------- Velu 3-isogeny ----------

def phi(P, p, b):
    if P is None:
        return None
    x, y = P
    x3 = pow(x, 3, p)
    inv_x2 = pow((x * x) % p, -1, p)
    inv_x3 = pow(x3, -1, p)
    X = ((x3 + 4 * b) % p) * inv_x2 % p
    Y = (y * ((x3 - 8 * b) % p)) % p * inv_x3 % p
    return (X, Y)

# ---------- curve generation ----------

def generate_j0_prime_order_curves(n=15):
    """Deterministic 15 prime-order j=0 curves with p = 1 mod 3."""
    curves = []
    p = 1009
    while len(curves) < n:
        if p % 3 == 1 and is_prime_trial(p):
            for b in range(1, p):
                N = point_count(p, b)
                if is_prime_trial(N):
                    curves.append((p, b, N))
                    break
        p += 2
    return curves

def check_curve(p, b, rng, pairs=100):
    Nphi_target = (-27 * b) % p
    n_pairs = 0
    for _ in range(pairs):
        P = random_point(rng, p, b)
        Q = random_point(rng, p, b)
        assert on_curve(P, p, b) and on_curve(Q, p, b)
        phiP = phi(P, p, b)
        phiQ = phi(Q, p, b)
        assert on_curve(phiP, p, Nphi_target), ("phi(P) off curve", p, b)
        assert on_curve(phiQ, p, Nphi_target), ("phi(Q) off curve", p, b)
        S = ec_add(P, Q, p, b)
        phiS = phi(S, p, b)
        assert on_curve(phiS, p, Nphi_target), ("phi(P+Q) off curve", p, b)
        rhs = ec_add(phiP, phiQ, p, Nphi_target)
        assert phiS == rhs, ("homomorphism failed", p, b, P, Q)
        n_pairs += 1
    return n_pairs

def main():
    rng = random.Random(7350)
    curves = [(2**256 - 2**32 - 977, 7, None)] + generate_j0_prime_order_curves(15)
    total_pairs = 0
    for (p, b, N) in curves:
        total_pairs += check_curve(p, b, rng, pairs=100)
    out = {
        "ok": True,
        "curves": len(curves),
        "pairs_checked": total_pairs,
        "curve_membership_ok": True,
        "homomorphism_ok": True,
    }
    print(json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
