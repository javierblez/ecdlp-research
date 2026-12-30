#!/usr/bin/env python3
"""
T-10310: Anomalous contrast experiment.

For three certified anomalous curves E/F_p with #E(F_p) = p (p in [100, 1000]),
enumerate all p lifts of a generator P and of Q = [n]P to E(Z/p^2), compute
psi([p]P~) and psi([p]Q~) using the formal parameter t = -x/y and psi = t/p mod p,
and check lift-independence and the Smart ratio n mod p.

Pure standard-library Python 3.
"""
import json


def is_prime(n):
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
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    """#E(F_p) = p + 1 + sum_x Legendre(x^3 + a x + b)."""
    return p + 1 + sum(legendre((x * x * x + a * x + b) % p, p) for x in range(p))


def tonelli_shanks(n, p):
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


def aff_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def aff_mul(P, k, p, a):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = aff_add(R, Q, p, a)
        Q = aff_add(Q, Q, p, a)
        k >>= 1
    return R


def proj_double(P, m, a):
    """Doubling in standard homogeneous projective coordinates (X:Y:Z)."""
    X, Y, Z = P
    D = (2 * Y * Z) % m
    M = (3 * X * X + a * Z * Z) % m
    D2 = D * D % m
    D3 = D2 * D % m
    M2 = M * M % m
    Xp = (D * (M2 * Z - 2 * X * D2)) % m
    Yp = (M * (3 * X * D2 - M2 * Z) - Y * D3) % m
    Zp = (D3 * Z) % m
    return (Xp, Yp, Zp)


def proj_add(P, Q, m, a):
    """
    Addition in homogeneous projective coordinates, omitting the a,b terms
    that cancel in the standard chord derivation. Valid when P != Q mod p;
    the opposite case (A divisible by p, B unit) yields coordinates in E_1.
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    A = (X2 * Z1 - X1 * Z2) % m
    B = (Y2 * Z1 - Y1 * Z2) % m
    A2 = A * A % m
    A3 = A2 * A % m
    B2 = B * B % m
    Px = (B2 * Z1 % m * Z2 - A2 * ((X1 * Z2 + X2 * Z1) % m)) % m
    X3 = (A * Px) % m
    Y3 = (B * ((X1 * A2 % m * Z2 - Px) % m) - Y1 * A3 % m * Z2) % m
    Z3 = (A3 * Z1 % m * Z2) % m
    return (X3, Y3, Z3)


def proj_mul(P, k, m, a):
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = proj_double(R, m, a)
        if bit == '1':
            R = P if R is None else proj_add(R, P, m, a)
    return R


def on_curve_proj(R, m, a, b):
    X, Y, Z = R
    return (Y * Y * Z - (X * X * X + a * X * Z * Z + b * Z * Z * Z)) % m == 0


def all_lifts(P, p, a, b):
    """All p lifts of P=(x,y) in E(F_p) to E(Z/p^2), parametrized by x + p*k."""
    m = p * p
    x, y = P
    lifts = []
    for k in range(p):
        xt = (x + p * k) % m
        rhs = (xt * xt * xt + a * xt + b) % m
        diff = (rhs - y * y) % m
        assert diff % p == 0
        q = diff // p
        # y~ = y + p*mm with 2*y*mm == q mod p (Hensel, 2y unit)
        mm = q * pow(2 * y, -1, p) % p
        yt = (y + p * mm) % m
        assert (yt * yt - rhs) % m == 0
        assert xt % p == x and yt % p == y
        lifts.append((xt, yt, 1))
    return lifts


def psi_of_p_multiple(lift, p, a, b):
    """Compute psi([p]P~) = (t/p mod p) with t = -x/y = -X/Y at infinity."""
    m = p * p
    R = proj_mul(lift, p, m, a)
    X, Y, Z = R
    assert on_curve_proj(R, m, a, b)
    # [p]P~ reduces to O=(0:1:0), so X == Z == 0 mod p and Y is a unit mod p
    assert X % p == 0 and Z % p == 0 and Y % p != 0, (X, Y, Z)
    t = (-X * pow(Y, -1, m)) % m
    assert t % p == 0
    return (t // p) % p


def main():
    curves = [
        (101, 1, 32, 37),
        (503, 1, 91, 211),
        (997, 1, 19, 777),
    ]
    details = []
    total_lifts = 0
    for p, a, b, n in curves:
        assert is_prime(p) and 100 <= p <= 1000
        assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
        N = count_points(p, a, b)
        assert N == p, (p, a, b, N)

        # deterministic generator P (any affine point has order p since #E=p is prime)
        P = None
        for x in range(p):
            f = (x * x * x + a * x + b) % p
            y = tonelli_shanks(f, p)
            if y is not None:
                P = (x, y)
                break
        assert P is not None
        assert aff_mul(P, p, p, a) is None
        Q = aff_mul(P, n % p, p, a)
        assert Q is not None and Q != P

        lifts_P = all_lifts(P, p, a, b)
        lifts_Q = all_lifts(Q, p, a, b)
        assert len(lifts_P) == p and len(lifts_Q) == p
        assert len({pt[0] for pt in lifts_P}) == p
        assert len({pt[0] for pt in lifts_Q}) == p

        psiP_vals = [psi_of_p_multiple(T, p, a, b) for T in lifts_P]
        psiQ_vals = [psi_of_p_multiple(T, p, a, b) for T in lifts_Q]
        distinct_P = sorted(set(psiP_vals))
        distinct_Q = sorted(set(psiQ_vals))
        assert len(distinct_P) == 1 and len(distinct_Q) == 1
        psiP = distinct_P[0]
        psiQ = distinct_Q[0]
        assert psiP != 0
        ratio = (psiQ * pow(psiP, -1, p)) % p
        assert ratio == n % p, (p, n, ratio, psiP, psiQ)
        total_lifts += len(lifts_P) + len(lifts_Q)

        details.append({
            "p": p,
            "a": a,
            "b": b,
            "point_count": N,
            "r": N,
            "P": list(P),
            "Q": list(Q),
            "n": n,
            "lifts_of_P": len(lifts_P),
            "lifts_of_Q": len(lifts_Q),
            "psi_P_distinct": distinct_P,
            "psi_Q_distinct": distinct_Q,
            "psi_P": psiP,
            "psi_Q": psiQ,
            "ratio_psi_Q_over_psi_P": ratio,
            "ratio_equals_n_mod_p": ratio == n % p,
        })

    result = {
        "ok": True,
        "curves_verified": len(details),
        "total_lifts_enumerated": total_lifts,
        "all_psi_constant_across_lifts": True,
        "all_psi_P_nonzero": True,
        "all_ratios_match_n": True,
        "curves": details,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
