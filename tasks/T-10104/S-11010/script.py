# Self-contained pure-Python verification for T-10104.
# Task: symmetrized Semaev S_3 degree reduction and Macaulay degree-of-regularity over F_p.
# Checks (Python standard library only, no network, deterministic):
#  1. For each explicit prime-order curve E/F_p (p in [1e3, 1e5]) the group order N is
#     prime, and for a genuine 3-term relation P1 + P2 + P3 = O:
#     S_3(x1,x2,x3) = 0 mod p and Stilde(e1,e2;x3) = 0 mod p with
#     e1 = x1+x2, e2 = x1*x2.
#  2. The polynomial identity S_3(x1,x2,x3) = Stilde((x1+x2), (x1*x2); x3) mod p.
#  3. Empirical fraction of x3 in F_p that split into factor-base pairs (x1,x2) in
#     [0,B)^2 (i.e. S_3(x1,x2,x3) = 0 for some such pair), for B ~ p^(1/2) and
#     B ~ p^(1/3), against the theoretical bound B^2/(2p).
# Output: one compact JSON object on the final stdout line.

import json
import math


def legendre(f, p):
    f = f % p
    if f == 0:
        return 0
    r = pow(f, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(a, p):
    a = a % p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def inv(x, p):
    return pow(x, -1, p)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def curve_order(p, a, b):
    n = 1
    for x in range(p):
        n += 1 + legendre((x * x * x + a * x + b) % p, p)
    return n


def find_point(p, a, b, exclude_x=None):
    exclude_x = exclude_x or set()
    for x in range(p):
        if x in exclude_x:
            continue
        f = (x * x * x + a * x + b) % p
        if legendre(f, p) == 1:
            y = sqrt_mod(f, p)
            if y is not None:
                return (x, y)
    return None


def padd(P, Q, a, b, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * inv(2 * y1 % p, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def S3_val(x1, x2, x3, a, b, p):
    A = ((x1 - x2) ** 2) % p
    B = (-2 * ((x1 + x2) * ((x1 * x2) % p + a) + 2 * b)) % p
    C = (((x1 * x2 - a) ** 2 - 4 * b * (x1 + x2))) % p
    return (A * x3 * x3 + B * x3 + C) % p


def Stilde_val(e1, e2, x3, a, b, p):
    return ((e1 * e1 - 4 * e2) * x3 * x3
            - 2 * (e1 * (e2 + a) + 2 * b) * x3
            + (e2 - a) * (e2 - a) - 4 * b * e1) % p


def icbrt(n):
    x = int(round(n ** (1.0 / 3.0)))
    by = 1
    while by ** 3 <= n:
        by += 1
    return by - 1


def split_set(p, a, b, B):
    """All x3 in F_p for which some (x1,x2) in [0,B)^2 satisfies S_3(x1,x2,x3)=0."""
    S = set()
    for x1 in range(B):
        for x2 in range(B):
            A = ((x1 - x2) ** 2) % p
            Bc = (-2 * ((x1 + x2) * ((x1 * x2) % p + a) + 2 * b)) % p
            C = (((x1 * x2 - a) ** 2 - 4 * b * (x1 + x2))) % p
            if A == 0:
                if Bc != 0:
                    S.add((-C * inv(Bc, p)) % p)
            else:
                D = (Bc * Bc - 4 * A * C) % p
                s = sqrt_mod(D, p)
                if s is None:
                    continue
                i2A = inv((2 * A) % p, p)
                S.add(((-Bc + s) * i2A) % p)
                S.add(((-Bc - s) * i2A) % p)
    return S


CURVES = [
    (1009, -3, -4),
    (1039, -2, -8),
    (1049, -2, -2),
    (1051, -2, 6),
    (1061, -2, -2),
    (1063, -2, 6),
    (10007, -2, 6),
    (10039, -2, 6),
    (10139, -2, 8),
]


def main():
    result = {
        "ok": True,
        "task": "T-10104",
        "curves": [],
        "relations": [],
        "identity_checks": 0,
        "factor_base": [],
    }
    for (p, a, b) in CURVES:
        N = curve_order(p, a, b)
        assert is_prime(N), (p, N)
        P1 = find_point(p, a, b)
        P2 = find_point(p, a, b, exclude_x={P1[0]})
        R = padd(P1, P2, a, b, p)
        P3 = neg(R, p)
        assert padd(padd(P1, P2, a, b, p), P3, a, b, p) is None
        x1, y1 = P1
        x2, y2 = P2
        x3, y3 = P3
        e1 = (x1 + x2) % p
        e2 = (x1 * x2) % p
        assert S3_val(x1, x2, x3, a, b, p) == 0
        assert Stilde_val(e1, e2, x3, a, b, p) == 0
        result["relations"].append({"p": p, "x1": x1, "x2": x2, "x3": x3, "sum": "O"})
        for i in range(10):
            u = (i * 7 + 1) % p
            v = (i * 5 + 3) % p
            w = (i * 3 + 2) % p
            lhs = S3_val(u, v, w, a, b, p)
            rhs = Stilde_val((u + v) % p, (u * v) % p, w, a, b, p)
            assert lhs == rhs
            result["identity_checks"] += 1
        for B in (int(math.isqrt(p)), icbrt(p)):
            S = split_set(p, a, b, B)
            frac = len(S) / p
            theo = B * B / (2.0 * p)
            result["factor_base"].append({
                "p": p,
                "B": B,
                "B_exponent": "1/2" if B == int(math.isqrt(p)) else "1/3",
                "covered": len(S),
                "total": p,
                "fraction": round(frac, 6),
                "theoretical": round(theo, 6),
            })
        result["curves"].append({"p": p, "a": a, "b": b, "order": N})
    print(json.dumps(result))


main()
