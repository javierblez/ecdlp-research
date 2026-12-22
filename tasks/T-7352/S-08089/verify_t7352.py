#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-7352 (J0-Velu-3Isogeny.3).

For secp256k1 (p = 2^256 - 2^32 - 977, b = 7) and 15 deterministic
prime-order j = 0 curves E_b : y^2 = x^3 + b over primes p == 1 (mod 3):

  * phi : E_b -> E_{-27b},   phi(x,y) = ((x^3+4b)/x^2, y(x^3-8b)/x^3),
    extended by phi(O) = phi(0, +/-sqrt(b)) = O (the 3-point kernel);
  * dual phi_hat : E_{-27b} -> E_b,
        phi_hat(X,Y) = ((X^3 - 108b)/(9 X^2), Y(X^3 + 216b)/(27 X^3)),
    extended by phi_hat(O) = phi_hat(0, +/-sqrt(-27b)) = O;
  * iota : E_b -> E_{-27b},  iota(x,y) = (s^2 x, s^3 y) with s^2 = -3.

For 100 deterministic random points per curve (1600 total), it checks:
  (1) phi(P) lies on E_{-27b} and iota(P) lies on E_{-27b};
  (2) exact dual composition phi_hat(phi(P)) = [3]P on E_b;
  (3) exact ECDLP transfer phi([k]P) = [k]phi(P) for random k in [1, r-1],
      on E_{-27b}, demonstrating the identity discrete-log transfer k |-> k.

Only Python stdlib is used.  The final stdout is one compact JSON object.
"""

import json
import random

SECP_P = 2**256 - 2**32 - 977
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def is_prime_trial(n: int) -> bool:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a: int, p: int):
    """Tonelli-Shanks square root mod odd prime p; None for non-residue."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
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
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def ec_add(P, Q, p: int, b: int):
    """Affine addition on y^2 = x^3 + b; None denotes O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int, b: int):
    if k < 0:
        Q = ec_mul(-k, P, p, b)
        return None if Q is None else (Q[0], (-Q[1]) % p)
    R, Q = None, P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, b)
        Q = ec_add(Q, Q, p, b)
        k >>= 1
    return R


def on_curve(P, p: int, b: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + b)) % p == 0


def random_point(rng: random.Random, p: int, b: int):
    """Uniform-style random affine point, including x = 0 kernel cases."""
    while True:
        x = rng.randrange(p)
        rhs = (x * x % p * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        if y != 0 and rng.randrange(2):
            y = (-y) % p
        return (x, y)


def point_count(p: int, b: int) -> int:
    total = 1
    half = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, half, p) == 1:
            total += 2
    return total


def generate_j0_prime_order_curves(n: int = 15):
    """Deterministic prime-order j=0 curves: p == 1 (mod 3), starting at 1009."""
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


def phi(P, p: int, b: int):
    """Velu 3-isogeny E_b -> E_{-27b}; kernel x = 0 maps to O."""
    if P is None:
        return None
    x, y = P
    if x % p == 0:
        return None
    x2 = x * x % p
    x3 = x2 * x % p
    X = (x3 + 4 * b) % p * pow(x2, -1, p) % p
    Y = (y * ((x3 - 8 * b) % p)) % p * pow(x3, -1, p) % p
    return (X, Y)


def dual_phi(P, p: int, b: int):
    """Dual 3-isogeny E_{-27b} -> E_b; kernel X = 0 maps to O."""
    if P is None:
        return None
    X, Y = P
    if X % p == 0:
        return None
    X2 = X * X % p
    X3 = X2 * X % p
    x = (X3 - 108 * b) % p * pow(9 * X2 % p, -1, p) % p
    y = (Y * ((X3 + 216 * b) % p)) % p * pow(27 * X3 % p, -1, p) % p
    return (x, y)


def iota(P, p: int, b: int, s: int):
    """Isomorphism E_b -> E_{-27b} using s^2 = -3."""
    if P is None:
        return None
    x, y = P
    s2 = s * s % p
    s3 = s2 * s % p
    return (s2 * x % p, s3 * y % p)


def check_curve(p: int, b: int, r: int, rng: random.Random, trials: int = 100):
    s = sqrt_mod(-3 % p, p)
    assert s is not None and (s * s + 3) % p == 0
    target_b = (-27 * b) % p
    # Explicit kernel checks when the x = 0 points are defined over F_p.
    sb = sqrt_mod(b, p)
    if sb is not None:
        for Pk in ((0, sb), (0, (-sb) % p)):
            assert on_curve(Pk, p, b) and ec_mul(3, Pk, p, b) is None
            assert phi(Pk, p, b) is None
    st = sqrt_mod(target_b, p)
    if st is not None:
        for Qk in ((0, st), (0, (-st) % p)):
            assert on_curve(Qk, p, target_b) and ec_mul(3, Qk, p, target_b) is None
            assert dual_phi(Qk, p, b) is None
    dual_ok = 0
    transfer_ok = 0
    iso_ok = 0
    for _ in range(trials):
        P = random_point(rng, p, b)
        assert on_curve(P, p, b)
        Q = phi(P, p, b)
        assert on_curve(Q, p, target_b)
        # (1) Isomorphism E_b -> E_{-27b}.
        IP = iota(P, p, b, s)
        assert on_curve(IP, p, target_b)
        iso_ok += 1
        # (2) Exact dual composition phi_hat(phi(P)) = [3]P.
        back = dual_phi(Q, p, b)
        assert on_curve(back, p, b)
        threeP = ec_mul(3, P, p, b)
        assert back == threeP, ("dual composition failed", p, b, P, Q, back, threeP)
        dual_ok += 1
        # (3) Exact ECDLP transfer phi([k]P) = [k]phi(P), random k.
        k = rng.randrange(1, r)
        lhs = phi(ec_mul(k, P, p, b), p, b)
        rhs = ec_mul(k, Q, p, target_b)
        assert on_curve(lhs, p, target_b) and lhs == rhs, (
            "ECDLP transfer failed", p, b, P, k, lhs, rhs
        )
        transfer_ok += 1
    return dual_ok, transfer_ok, iso_ok


def main() -> None:
    rng = random.Random(7352)
    curves = [(SECP_P, SECP_B, SECP_R)] + generate_j0_prime_order_curves(15)
    dual_total = transfer_total = iso_total = 0
    for (p, b, r) in curves:
        d, t, i = check_curve(p, b, r, rng, trials=100)
        dual_total += d
        transfer_total += t
        iso_total += i
    out = {
        "ok": True,
        "curves": len(curves),
        "dual_checks": dual_total,
        "transfer_checks": transfer_total,
        "iso_checks": iso_total,
        "dual_ok": dual_total == 100 * len(curves),
        "transfer_ok": transfer_total == 100 * len(curves),
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
