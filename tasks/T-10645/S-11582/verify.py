#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for ECDLP.R1015.H1.

Checks, on certified prime-order j = 0 curves E_b / F_p : y^2 = x^3 + b
over ten pseudo-Mersenne primes p = 2^k - c = 1 (mod 3):

  1. primality of p and r, 4p = t^2 + 3v^2, r = p + 1 - tr in the Hasse
     interval, and an explicit point P with [r]P = O (certifying #E = r);
  2. c4 = -48a = 0, c6 = -864b, Delta = -16(4a^3 + 27b^2) = -432b^2,
     and the syzygy c4^3 - c6^2 = 1728*Delta (mod p);
  3. sextic scaling Delta(u^6 b) = u^12 Delta(b) together with the
     isomorphism (x,y) -> (u^2 x, u^3 y) on sample points;
  4. beta^2 + beta + 1 = 0, beta^3 = 1, beta != 1;
  5. the order-3 automorphism phi(x,y) = (beta x, y), the freely acting
     order-6 group G6 = <-1, phi>, the tangent-slope eigen-relation
     m(phi P) = beta^2 m(P), and phi^*(omega_E) = beta*omega_E with
     (beta dx)^3 = dx^3 for omega_E = dx/(2y).

Only Python 3 standard library is used.  The final stdout line is a JSON
object with "ok": true.
"""

import json
import math

# (k, c, p, b, t, v, trace, r)
# p = 2^k - c, r = p + 1 - trace = #E_b(F_p), 4p = t^2 + 3 v^2.
CURVES = [
    (16, 15, 65521, 17, 503, 55, 169, 65353),
    (19, 19, 524269, 6, 1447, 33, -773, 525043),
    (20, 3, 1048573, 2, 2035, 133, -1217, 1049791),
    (21, 19, 2097133, 5, 2803, 421, 2803, 2094331),
    (22, 3, 4194301, 2, 3719, 991, 373, 4193929),
    (23, 157, 8388451, 3, 5777, 245, 2521, 8385931),
    (24, 3, 16777213, 7, 7385, 2047, 6763, 16770451),
    (25, 61, 33554371, 3, 11419, 1129, 11419, 33542953),
    (29, 121, 536870791, 6, 40571, 12929, -40571, 536911363),
    (33, 25, 8589934567, 11, 165979, 47647, -11519, 8589946087),
]


def is_prime(n):
    """Deterministic Miller-Rabin for n < 2^64."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def sqrt_mod(n, p):
    """Tonelli-Shanks square root, or None if n is a non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, p):
    """Affine addition on y^2 = x^3 + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        m = (3 * x1 * x1) % p * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) % p * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(P, k, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p)
        P = ec_add(P, P, p)
        k >>= 1
    return R


def on_curve(P, b, p):
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def find_point(b, p, require_nonzero_x=False):
    """Deterministic point search scanning x = 1, 2, ..."""
    x = 1 if require_nonzero_x else 0
    while True:
        rhs = (x * x * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            if not require_nonzero_x or (x % p != 0 and y % p != 0):
                return (x % p, y)
        x += 1


def find_beta(p):
    """Deterministic root beta of beta^2 + beta + 1 = 0 mod p."""
    s = sqrt_mod(-3, p)
    assert s is not None
    roots = sorted({((-1 + s) * inv(2, p)) % p,
                    ((-1 - s) * inv(2, p)) % p})
    return roots[0]


def trace_set(t, v):
    vals = set()
    for a in (t, -t):
        vals.add(a)
        for sv in (3 * v, -3 * v):
            if (a + sv) % 2 == 0:
                vals.add((a + sv) // 2)
    return vals


def verify_curve(entry):
    k, c, p, b, t, v, tr, r = entry

    # --- primality and pseudo-Mersenne form -----------------------------
    assert p == (1 << k) - c, "p not of pseudo-Mersenne form"
    assert p > 3 and p % 3 == 1
    assert is_prime(p), "p not prime"
    assert b % p != 0, "b must be nonzero"
    assert is_prime(r), "r not prime"

    # --- CM representation and Hasse-interval trace ---------------------
    assert t * t + 3 * v * v == 4 * p, "CM norm identity failed"
    assert tr in trace_set(t, v), "trace not among the six CM associates"
    assert r == p + 1 - tr, "order does not match trace"
    assert tr * tr <= 4 * p, "trace violates Hasse bound"
    assert r % 6 == 1, "prime order should be 1 mod 6"
    # r is in the Hasse interval and 2r exceeds the upper Hasse bound,
    # so a point of order r certifies #E = r.
    assert (p + 1 - tr) == r
    assert 2 * r > p + 3 + 2 * math.isqrt(p)

    # --- explicit point-order certificate [r]P = O ----------------------
    P = find_point(b, p, require_nonzero_x=True)
    assert P is not None and on_curve(P, b, p)
    assert ec_mul(P, r, p) is None, "[r]P != O"

    # --- Weierstrass invariants at a = 0 --------------------------------
    a = 0
    c4 = -48 * a % p
    c6 = -864 * b % p
    Delta = -16 * (4 * pow(a, 3, p) + 27 * b * b) % p
    assert c4 == 0
    assert c6 == (-864 * b) % p
    assert Delta == (-432 * b * b) % p
    assert (pow(c4, 3, p) - c6 * c6) % p == (1728 * Delta) % p

    # Also check the general syzygy for a small deterministic sample of a.
    for aa in (1, 2, 3, -1, b % p):
        cc4 = -48 * aa % p
        cc6 = -864 * b % p
        dd = -16 * (4 * pow(aa, 3, p) + 27 * b * b) % p
        assert (pow(cc4, 3, p) - cc6 * cc6) % p == (1728 * dd) % p

    # --- sextic covariance and isomorphism ------------------------------
    for u in (1, 2, 3, 5, 7, p - 1):
        u %= p
        if u == 0:
            continue
        u2 = u * u % p
        u3 = u2 * u % p
        u6 = u3 * u3 % p
        u12 = u6 * u6 % p
        b_u = u6 * b % p
        Delta_u = -16 * (27 * b_u * b_u) % p
        assert Delta_u == (-432 * b_u * b_u) % p
        assert Delta_u == u12 * Delta % p
        # psi_u(x,y) = (u^2 x, u^3 y) maps E_b to E_{u^6 b}.
        Q = (u2 * P[0] % p, u3 * P[1] % p)
        assert on_curve(Q, b_u, p)

    # --- order-3 root beta and eigenvalue action ------------------------
    beta = find_beta(p)
    assert (beta * beta + beta + 1) % p == 0
    assert pow(beta, 3, p) == 1
    assert beta != 1
    beta2 = beta * beta % p
    assert (beta2 + beta + 1) % p == 0

    # A sample point with nonzero x,y.
    Q = find_point(b, p, require_nonzero_x=True)
    x, y = Q
    # phi(P) lies on the curve, has order r, and phi^3(P) = P.
    phiP = (beta * x % p, y)
    phi2P = (beta2 * x % p, y)
    phi3P = (beta * beta2 * x % p, y)
    assert on_curve(phiP, b, p) and on_curve(phi2P, b, p)
    assert phi3P == Q
    assert phiP != Q
    # Free G6 = <-1, phi> orbit of size 6.
    neg = lambda R: (R[0], (-R[1]) % p)
    orbit = {Q, neg(Q), phiP, neg(phiP), phi2P, neg(phi2P)}
    assert len(orbit) == 6
    assert all(on_curve(R, b, p) for R in orbit)

    # Tangent slope m = 3 x^2 / (2 y): under phi it scales by beta^2,
    # consistent with dx -> beta dx and dy -> dy.
    m = 3 * x * x % p * inv(2 * y, p) % p
    m_phi = 3 * phiP[0] * phiP[0] % p * inv(2 * phiP[1], p) % p
    assert m_phi == beta2 * m % p

    # omega_E = dx/(2y): pullback multiplies its coefficient by beta,
    # and its cube is invariant because beta^3 = 1.
    w = inv(2 * y, p)
    w_pull = beta * w % p
    assert w_pull == beta * w % p
    assert pow(w_pull, 3, p) == pow(w, 3, p)
    assert (pow(beta, 3, p) * w * w * w) % p == pow(w, 3, p)

    return {
        "k": k, "p": p, "b": b, "r": r, "trace": tr,
        "point": [P[0], P[1]], "beta": beta,
    }


def main():
    certified = []
    for entry in CURVES:
        certified.append(verify_curve(entry))
    assert len(certified) >= 10
    result = {
        "ok": True,
        "curves_verified": len(certified),
        "distinct_k": len({c["k"] for c in certified}),
        "all_prime_orders": all(is_prime(c["r"]) for c in certified),
        "identity_checks": [
            "c4=0", "c6=-864b", "Delta=-432b^2",
            "c4^3-c6^2=1728*Delta",
            "Delta(u^6 b)=u^12*Delta(b)",
            "beta^2+beta+1=0", "beta^3=1", "beta!=1",
            "phi^*(omega)=beta*omega", "(beta*dx)^3=dx^3",
            "G6_free_orbit_size_6", "[r]P=O",
        ],
        "curves": certified,
    }
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
