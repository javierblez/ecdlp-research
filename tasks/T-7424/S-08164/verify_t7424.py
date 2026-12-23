#!/usr/bin/env python3
"""T-7424 (Montgomery-Ladder.1) pure-stdlib verifier.

On a Montgomery curve
    E_{A,B} : B * y^2 = x^3 + A * x^2 + x   over F_p
with B != 0 and A^2 != 4 (mod p), the x-only differential addition formula
computes x(P + Q) from x(P), x(Q), x(P - Q) using
    u = (X_P - Z_P) * (X_Q + Z_Q)
    v = (X_P + Z_P) * (X_Q - Z_Q)
    X_{P+Q} = Z_{P-Q} * (u + v)^2
    Z_{P+Q} = X_{P-Q} * (u - v)^2.

This script checks, using only the Python standard library:
  (1) For Curve25519 (p = 2^255 - 19, A = 486662, B = 1) and 10 deterministic
      generated Montgomery curves, on 200 random point pairs per curve
      (2200 pairs total):
        - the sampled affine points lie on the curve;
        - full affine Montgomery addition and negation give P + Q and P - Q;
        - the x-only differential addition result equals x(P + Q) and the
          swapped-difference result equals x(P - Q) exactly in F_p;
        - the projective factorization identities
              (u + v)^2 = 4 (X_P X_Q - Z_P Z_Q)^2,
              (u - v)^2 = 4 (X_P Z_Q - Z_P X_Q)^2
          hold for random nonzero projective rescalings of all three points.
  (2) A final compact JSON object with "ok": true is printed on stdout.
"""

import json
import random

# Deterministic Miller-Rabin bases for all n < 2^64.
MR_BASES_64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR_BASES_64:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    if n <= 2:
        return 2
    n |= 1
    while not is_probable_prime(n):
        n += 2
    return n


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def mod_sqrt(a, p):
    """Tonelli-Shanks square root for odd prime p; returns one root."""
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # Factor p - 1 = q * 2^s with q odd.
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # Find a quadratic non-residue z.
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        # Find least i in (0, m) with t^(2^i) = 1.
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i == m:
                raise ValueError("no square root")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def on_curve(P, p, A, B):
    if P is None:
        return True
    x, y = P
    return (B * y * y - (x * x * x + A * x * x + x)) % p == 0


def random_point(rng, p, A, B):
    invB = pow(B, -1, p)
    while True:
        x = rng.randrange(1, p)
        rhs = (x * x * x + A * x * x + x) % p
        y2 = (rhs * invB) % p
        if y2 == 0:
            continue
        if legendre(y2, p) != 1:
            continue
        y = mod_sqrt(y2, p)
        if (y * y - y2) % p != 0:
            raise AssertionError("sqrt check failed")
        if rng.randrange(2):
            y = (-y) % p
        P = (x, y)
        if on_curve(P, p, A, B):
            return P


def aff_add(P, Q, p, A, B):
    """Full affine addition on B y^2 = x^3 + A x^2 + x."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2 and y1 == y2:
        if y1 == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow(2 * B * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def aff_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)


def xonly_differential_add(XP, ZP, XQ, ZQ, XD, ZD, p):
    """Return x(P+Q) = X_sum / Z_sum, or None if Z_sum == 0."""
    u = ((XP - ZP) * (XQ + ZQ)) % p
    v = ((XP + ZP) * (XQ - ZQ)) % p
    s = (u + v) % p
    d = (u - v) % p
    Xsum = (ZD * s * s) % p
    Zsum = (XD * d * d) % p
    if Zsum == 0:
        return None
    return (Xsum * pow(Zsum, -1, p)) % p


def check_h1_identity(XP, ZP, XQ, ZQ, p):
    u = ((XP - ZP) * (XQ + ZQ)) % p
    v = ((XP + ZP) * (XQ - ZQ)) % p
    lhs_plus = pow((u + v) % p, 2, p)
    rhs_plus = (4 * pow((XP * XQ - ZP * ZQ) % p, 2, p)) % p
    lhs_minus = pow((u - v) % p, 2, p)
    rhs_minus = (4 * pow((XP * ZQ - ZP * XQ) % p, 2, p)) % p
    return lhs_plus == rhs_plus and lhs_minus == rhs_minus


def generate_curves():
    """Curve25519 plus 10 deterministic generated Montgomery curves."""
    curves = [
        {
            "name": "Curve25519",
            "p": (1 << 255) - 19,
            "A": 486662,
            "B": 1,
        }
    ]
    rng = random.Random(7424)
    bit_sizes = [24, 28, 32, 36, 40, 44, 48, 52, 56, 64]
    for idx, bits in enumerate(bit_sizes):
        base = (1 << (bits - 1)) + rng.randrange(1 << (bits - 2))
        p = next_prime(base)
        while True:
            A = rng.randrange(p)
            if (A * A - 4) % p != 0:
                break
        B = rng.randrange(1, p)
        assert B % p != 0
        assert (A * A - 4) % p != 0
        curves.append({
            "name": "gen%02d_%dbit" % (idx + 1, bits),
            "p": p,
            "A": A,
            "B": B,
        })
    return curves


def main():
    pairs_per_curve = 200
    rng = random.Random(202607424)
    curves = generate_curves()

    total_pairs = 0
    total_identities = 0
    total_projective_checks = 0
    per_curve = []

    for curve in curves:
        p = curve["p"]
        A = curve["A"]
        B = curve["B"]
        accepted = 0
        rejected = 0
        identities = 0
        projective_checks = 0

        while accepted < pairs_per_curve:
            P = random_point(rng, p, A, B)
            Q = random_point(rng, p, A, B)
            if P == Q or P[0] == Q[0]:
                rejected += 1
                continue
            R = aff_add(P, Q, p, A, B)
            D = aff_add(P, aff_neg(Q, p), p, A, B)
            if R is None or D is None:
                rejected += 1
                continue
            xP = P[0]
            xQ = Q[0]
            xR = R[0]
            xD = D[0]
            if xD == 0:
                rejected += 1
                continue
            if not (on_curve(P, p, A, B) and on_curve(Q, p, A, B)
                    and on_curve(R, p, A, B) and on_curve(D, p, A, B)):
                raise AssertionError("sampled point not on curve")

            # x-only differential addition with affine difference x(P-Q).
            xsum = xonly_differential_add(xP, 1, xQ, 1, xD, 1, p)
            if xsum != xR:
                raise AssertionError(
                    "x-only sum mismatch on %s: %r != %r" % (curve["name"], xsum, xR))
            # Swapped difference coordinate recovers x(P-Q) from x(P), x(Q), x(P+Q).
            xdiff = xonly_differential_add(xP, 1, xQ, 1, xR, 1, p)
            if xdiff != xD:
                raise AssertionError(
                    "x-only difference mismatch on %s: %r != %r" % (curve["name"], xdiff, xD))

            # Lean H1 identities and projective scaling invariance.
            for _ in range(2):
                sP = rng.randrange(1, p)
                sQ = rng.randrange(1, p)
                sD = rng.randrange(1, p)
                XP, ZP = (sP * xP) % p, sP % p
                XQ, ZQ = (sQ * xQ) % p, sQ % p
                XD, ZD = (sD * xD) % p, sD % p
                if not check_h1_identity(XP, ZP, XQ, ZQ, p):
                    raise AssertionError("H1 identity mismatch on %s" % curve["name"])
                identities += 1
                xsum_proj = xonly_differential_add(XP, ZP, XQ, ZQ, XD, ZD, p)
                if xsum_proj != xR:
                    raise AssertionError(
                        "projective x-only mismatch on %s: %r != %r"
                        % (curve["name"], xsum_proj, xR))
                projective_checks += 1

            accepted += 1

        total_pairs += accepted
        total_identities += identities
        total_projective_checks += projective_checks
        per_curve.append({
            "name": curve["name"],
            "bits": p.bit_length(),
            "pairs": accepted,
            "rejected": rejected,
            "h1_identities": identities,
            "projective_pairs": projective_checks,
        })

    result = {
        "ok": True,
        "curves_checked": len(curves),
        "pairs_per_curve": pairs_per_curve,
        "total_pairs": total_pairs,
        "h1_identities_checked": total_identities,
        "projective_xonly_checks": total_projective_checks,
        "curve25519_checked": per_curve[0]["name"] == "Curve25519",
        "generated_curves_checked": len(curves) - 1,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
