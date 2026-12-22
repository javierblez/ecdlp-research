#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7351 (J0-Velu-3Isogeny.2).

For E_b: y^2 = x^3 + b over F_p (p = 1 mod 3), let
  phi(x,y) = ((x^3 + 4b)/x^2, y(x^3 - 8b)/x^3) : E_b -> E_{-27b},
  iota(x,y) = (s^2 x, s^3 y), s^2 = -3 mod p,
  psi = iota^{-1} o phi in End(E_b).
On secp256k1 and 15 deterministic prime-order j=0 curves, the script takes
100 deterministic random points per curve and verifies
  psi(P) = +/- [2*lambda + 1]P   and   psi(psi(P)) = [-3]P,
where [omega]P = [lambda]P for the cube root of unity
omega = (-1 + s)/2 in F_p.  Output is one compact JSON object.
"""
import json
import math
import random
from hashlib import sha256

SECP = {
    "name": "secp256k1",
    "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    "r": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    "b": 7,
    "Gx": 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    "Gy": 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
}


def is_prime_small(n):
    n = int(n)
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def next_prime(n):
    n = int(n)
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not is_prime_small(n):
        n += 2
    return n


def mod_sqrt(n, p):
    """Tonelli-Shanks square root modulo odd prime p; None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b % p, t * b * b % p, b * b % p, i
    return r


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, p):
    """Affine addition on y^2 = x^3 + b (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 % p) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def _jdouble(X, Y, Z, p):
    """Jacobian doubling on y^2 = x^3 + b (a = 0)."""
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    Y2 = Y * Y % p
    S = 4 * X * Y2 % p
    M = 3 * X * X % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    return (X3, Y3, 2 * Y * Z % p)


def _jadd(P, Q, p):
    """Jacobian addition on y^2 = x^3 + b (a = 0)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1Z1 = Z1 * Z1 % p
    Z2Z2 = Z2 * Z2 % p
    U1 = X1 * Z2Z2 % p
    U2 = X2 * Z1Z1 % p
    S1 = Y1 * Z2 * Z2Z2 % p
    S2 = Y2 * Z1 * Z1Z1 % p
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    if H == 0:
        if R == 0:
            return _jdouble(X1, Y1, Z1, p)
        return (0, 1, 0)
    H2 = H * H % p
    H3 = H * H2 % p
    U1H2 = U1 * H2 % p
    X3 = (R * R - H3 - 2 * U1H2) % p
    Y3 = (R * (U1H2 - X3) - S1 * H3) % p
    return (X3, Y3, H * Z1 * Z2 % p)


def ec_mul(k, P, p):
    """Scalar multiplication using Jacobian coordinates, returning affine."""
    if k < 0:
        return ec_neg(ec_mul(-k, P, p), p)
    if k == 0 or P is None:
        return None
    R = (0, 1, 0)
    Q = (P[0], P[1], 1)
    while k:
        if k & 1:
            R = _jadd(R, Q, p)
        Q = _jdouble(Q[0], Q[1], Q[2], p)
        k >>= 1
    X, Y, Z = R
    if Z == 0:
        return None
    zi = pow(Z, p - 2, p)
    zi2 = zi * zi % p
    return (X * zi2 % p, Y * zi2 * zi % p)


def find_point(p, b):
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        y = mod_sqrt(rhs, p)
        if y is not None:
            return (x, y)
    return None


def trace_bsgs(p, b, P, bound):
    """Find t in [-bound, bound] with [p+1-t]P = O via BSGS on [p+1+bound]P."""
    two_b = 2 * bound
    m = math.isqrt(two_b) + 1
    if m * m < two_b + 1:
        m += 1
    baby = {}
    cur = None
    for j in range(m):
        baby.setdefault(cur, j)
        cur = ec_add(cur, P, p)
    R = ec_add(ec_mul(p + 1, P, p), ec_mul(bound, P, p), p)
    step = ec_neg(ec_mul(m, P, p), p)
    for i in range((two_b + m - 1) // m + 1):
        if R in baby:
            n = i * m + baby[R]
            if 0 <= n <= two_b:
                t = n - bound
                N = p + 1 - t
                if N > 0 and ec_mul(N, P, p) is None:
                    return t, N
        R = ec_add(R, step, p)
    return None


def certify_j0_prime_order_curve(p, b):
    """Return (P, r, t) with certified prime order r != p, else None."""
    if b % p == 0:
        return None
    P = find_point(p, b)
    if P is None or P[1] == 0:
        return None
    bound = 2 * math.isqrt(p) + 2
    res = trace_bsgs(p, b, P, bound)
    if res is None:
        return None
    t, N = res
    if N <= 4 * math.isqrt(p) or N == p or not is_prime_small(N):
        return None
    if abs(p + 1 - N) > bound or ec_mul(N, P, p) is not None:
        return None
    if (P[1] ** 2 - (P[0] ** 3 + b)) % p != 0:
        return None
    return P, N, t


def generate_j0_curves(seed="96351", count=15, bits=20):
    lo, hi = 1 << (bits - 1), 1 << bits
    offset = int.from_bytes(sha256(seed.encode()).digest()[:2], "big") % 1000
    p = next_prime(lo + offset)
    curves = []
    primes = []
    timing = {"offset": offset, "primes_tested": 0, "skipped_primes": [],
              "scanned_p_max": p}
    while len(curves) < count:
        if p >= hi:
            raise RuntimeError("ran out of %d-bit primes" % bits)
        if p % 3 == 1:
            timing["primes_tested"] += 1
            timing["scanned_p_max"] = p
            for b in range(1, 1000):
                cert = certify_j0_prime_order_curve(p, b)
                if cert is not None:
                    P, r, t = cert
                    curves.append({"name": "j0_p%d" % p, "p": p, "b": b,
                                   "r": r, "t": t, "G": P})
                    primes.append(p)
                    break
            else:
                timing["skipped_primes"].append(p)
        p = next_prime(p + 1)
    timing["primes_used"] = primes
    return curves, seed, timing


def evaluate_curve(curve, index):
    """Run 100-point psi identity checks; raises AssertionError on failure."""
    name, p, b, r = curve["name"], curve["p"], curve["b"], curve["r"]
    G = curve["G"]
    # s^2 = -3 mod p, omega = (-1+s)/2 is a primitive cube root of unity.
    s = mod_sqrt(p - 3, p)
    assert s is not None and (s * s + 3) % p == 0
    omega = ((-1 + s) * pow(2, p - 2, p)) % p
    assert omega != 1 and (omega * omega + omega + 1) % p == 0
    assert (2 * omega + 1) % p == s

    # Roots lambda of lambda^2 + lambda + 1 = 0 mod r; select [omega]G=[lambda]G.
    sr = mod_sqrt(r - 3, r)
    assert sr is not None and (sr * sr + 3) % r == 0
    inv2r = pow(2, r - 2, r)
    lam1 = ((-1 + sr) * inv2r) % r
    lam2 = ((-1 - sr) * inv2r) % r
    assert (lam1 * lam1 + lam1 + 1) % r == 0 and (lam2 * lam2 + lam2 + 1) % r == 0
    wP = ((omega * G[0]) % p, G[1])
    if ec_mul(lam1, G, p) == wP:
        lam = lam1
    else:
        assert ec_mul(lam2, G, p) == wP
        lam = lam2
    assert (lam * lam + lam + 1) % r == 0
    assert ((2 * lam + 1) ** 2 + 3) % r == 0

    s2 = s * s % p
    s3 = s2 * s % p
    inv_s2 = pow(s2, p - 2, p)
    inv_s3 = pow(s3, p - 2, p)
    scalar = (2 * lam + 1) % r
    minus3 = (-3) % r

    def iota_inv_phi(Q):
        if Q is None:
            return None
        x, y = Q
        if x == 0:
            return None
        x2 = x * x % p
        x3 = x2 * x % p
        X = (x3 + 4 * b) * pow(x2, p - 2, p) % p
        Y = y * (x3 - 8 * b) * pow(x3, p - 2, p) % p
        # phi(Q) must lie on E_{-27b}: Y^2 = X^3 - 27b.
        assert (Y * Y - (X * X * X - 27 * b)) % p == 0
        return (X * inv_s2 % p, Y * inv_s3 % p)

    rng = random.Random(7351 * 100 + index)
    plus = minus = psi_sq_ok = on_curve_ok = phi_on_target = 0
    for _ in range(100):
        k = rng.randrange(1, r)
        Q = ec_mul(k, G, p)
        assert Q is not None
        # Confirm phi(Q) on target and iota^{-1}(phi(Q)) on E_b.
        if Q[0] != 0:
            x, y = Q
            x2 = x * x % p
            x3 = x2 * x % p
            X = (x3 + 4 * b) * pow(x2, p - 2, p) % p
            Y = y * (x3 - 8 * b) * pow(x3, p - 2, p) % p
            if (Y * Y - (X * X * X - 27 * b)) % p == 0:
                phi_on_target += 1
        Z = iota_inv_phi(Q)
        if Z is None or (Z[1] ** 2 - (Z[0] ** 3 + b)) % p == 0:
            on_curve_ok += 1
        T = ec_mul(scalar, Q, p)
        if Z == T:
            plus += 1
        elif Z == ec_neg(T, p):
            minus += 1
        else:
            raise AssertionError("psi(P) != +/-[2lambda+1]P on %s" % name)
        if iota_inv_phi(Z) == ec_mul(minus3, Q, p):
            psi_sq_ok += 1
        else:
            raise AssertionError("psi(psi(P)) != [-3]P on %s" % name)

    assert plus + minus == 100 and psi_sq_ok == 100 and phi_on_target == 100
    assert on_curve_ok == 100
    row = {
        "name": name, "p": p, "b": b, "r": r,
        "trace": curve.get("t", p + 1 - r),
        "s": s, "omega": omega, "lambda": lam,
        "points": 100, "plus": plus, "minus": minus,
        "sign": "plus" if plus == 100 else ("minus" if minus == 100 else "mixed"),
        "psi_sq_ok": psi_sq_ok, "phi_on_target_ok": phi_on_target,
        "psi_on_curve_ok": on_curve_ok,
    }
    return row


def main():
    out = {"ok": True, "task": "T-7351"}
    gen, seed, ginfo = generate_j0_curves()
    curves = [dict(SECP, t=SECP["p"] + 1 - SECP["r"], G=(SECP["Gx"], SECP["Gy"]))]
    curves.extend(gen)
    rows = []
    for idx, curve in enumerate(curves):
        # Basic curve sanity: generator on y^2 = x^3 + b.
        p, b, G = curve["p"], curve["b"], curve["G"]
        assert (G[1] ** 2 - (G[0] ** 3 + b)) % p == 0
        rows.append(evaluate_curve(curve, idx))
    total_points = sum(row["points"] for row in rows)
    total_plus = sum(row["plus"] for row in rows)
    total_minus = sum(row["minus"] for row in rows)
    gen_rows = rows[1:]
    out["curves"] = rows
    out["summary"] = {
        "curve_count": len(rows),
        "secp256k1_included": rows[0]["name"] == "secp256k1",
        "generated_j0_curves": len(rows) - 1,
        "seed": seed,
        "bits": 20,
        "offset": ginfo["offset"],
        "primes_tested": ginfo["primes_tested"],
        "skipped_primes": ginfo["skipped_primes"],
        "generated_p_min": min(row["p"] for row in gen_rows),
        "generated_p_max": max(row["p"] for row in gen_rows),
        "generated_r_min": min(row["r"] for row in gen_rows),
        "generated_r_max": max(row["r"] for row in gen_rows),
        "points_per_curve": 100,
        "total_points": total_points,
        "sqrt_minus3_square_ok": len(rows),
        "lambda_from_omega_ok": len(rows),
        "psi_eq_plus_minus_2lambda_plus_1_pts": total_plus + total_minus,
        "plus_pts": total_plus,
        "minus_pts": total_minus,
        "psi_sq_eq_minus3_pts": sum(row["psi_sq_ok"] for row in rows),
        "phi_target_on_curve_pts": sum(row["phi_on_target_ok"] for row in rows),
        "all_ok": True,
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
