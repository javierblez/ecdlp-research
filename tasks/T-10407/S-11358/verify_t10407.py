#!/usr/bin/env python3
"""Deterministic pure-Python verification of T-10407.

Checks first-order Weierstrass deformation linearity, the Euler-scaling Ward
identity, evenness of the complementary j-deformation invariant, and the
pseudorandomness of delta_j on the canonical half-group for 8 prime-order
curves E/F_p: y^2 = x^3 + x + b, p in {101,131,151,191,223,251,307,353}.
"""
import json
import math
import sys

PRIMES = [101, 131, 151, 191, 223, 251, 307, 353]
A = 1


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


def curve_order(p, a, b):
    # p + 1 + sum_x legendre(x^3 + a x + b, p)
    total = p + 1
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if f == 0:
            continue
        leg = pow(f, (p - 1) // 2, p)
        total += 1 if leg == 1 else -1
    return total


def find_curve(p):
    a = A
    b = 1
    while b < p:
        disc = (4 * a * a * a + 27 * b * b) % p
        cond = (4 * a * a + 9 * b * b) % p
        if disc != 0 and cond != 0:
            r = curve_order(p, a, b)
            if r != p and is_prime(r):
                return b, r
        b += 1
    raise RuntimeError("no curve found for p=%d" % p)


def sqrt_table(p):
    table = {}
    for y in range(p):
        s = (y * y) % p
        if s not in table or y < table[s]:
            table[s] = y
    return table


def affine_points(p, a, b):
    st = sqrt_table(p)
    pts = []
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if f in st:
            y = st[f]
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    pts.sort()
    return pts


def add_p(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul_p(k, P, a, p):
    R = None
    B = P
    while k:
        if k & 1:
            R = add_p(R, B, a, p)
        B = add_p(B, B, a, p)
        k >>= 1
    return R


# --- Lifted arithmetic modulo p^2 on y^2 = x^3 + A x + B ---
def add_lift(P, Q, A, B, M, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    x1p, y1p = x1 % p, y1 % p
    x2p, y2p = x2 % p, y2 % p
    if x1p == x2p and (y1p + y2p) % p == 0:
        # Sum lies in the kernel of reduction; handled by caller when needed.
        raise ValueError("lift addition reduced to O")
    if x1p == x2p and y1p == y2p:
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % M, -1, M)) % M
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % M, -1, M)) % M
    x3 = (lam * lam - x1 - x2) % M
    y3 = (lam * (x1 - x3) - y1) % M
    return (x3, y3)


def mul_lift(k, P, A, B, M, p):
    # Left-to-right binary scalar multiplication; all intermediate reductions
    # stay affine for 0 < k <= r-1 on a prime-order curve.
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = add_lift(R, R, A, B, M, p)
        if bit == '1':
            R = P if R is None else add_lift(R, P, A, B, M, p)
    return R


def hensel_lift_point(x0, y0, u, v, a, b, p):
    M = p * p
    A = (a + p * u) % M
    B = (b + p * v) % M
    f0 = x0 * x0 * x0 + a * x0 + b
    diff = y0 * y0 - f0
    assert diff % p == 0
    c = (diff // p) % p
    s = ((u * x0 + v - c) * pow((2 * y0) % p, -1, p)) % p
    y = (y0 + p * s) % M
    x = x0 % M
    assert (y * y - (x * x * x + A * x + B)) % M == 0
    return (x, y), A, B


def r_torsion_x_shift(x0, y0, u, v, a, b, p, r):
    """Return xi such that the unique r-torsion lift has x = x0 + p*xi mod p^2."""
    M = p * p
    Q, A, B = hensel_lift_point(x0, y0, u, v, a, b, p)
    xQ, yQ = Q
    # A = [r-1] Q reduces to -Q mod p.
    Am1 = mul_lift(r - 1, Q, A, B, M, p)
    xA, yA = Am1
    assert xA % p == xQ % p and (yA + yQ) % p == 0
    # T = [r]Q lies in the kernel of reduction, parameter t = -x_T/y_T.
    # With A = -Q + T, translation formula gives xA = xQ - 2 yQ t.
    t = (-(xA - xQ) * pow((2 * yQ) % M, -1, M)) % M
    assert t % p == 0
    # Check consistency of the y-coordinate translation.
    assert (yA - (-yQ + (3 * xQ * xQ + A) * t)) % M == 0
    m = pow(p, -1, r)
    k = (p * m - 1) // r
    tk = (k * t) % M
    xhat = (xQ + 2 * yQ * tk) % M
    yhat = (yQ + (3 * xQ * xQ + A) * tk) % M
    assert xhat % p == x0
    # Certify exact r-torsion: [r-1](P_hat) == -P_hat mod p^2.
    Rm1 = mul_lift(r - 1, (xhat, yhat), A, B, M, p)
    assert Rm1 is not None
    assert Rm1[0] % M == xhat % M
    assert (Rm1[1] + yhat) % M == 0
    xi = ((xhat - x0) % M) // p
    return xi % p


def gammq(a, x):
    if x <= 0.0:
        return 1.0
    if x < a + 1.0:
        ap = a
        summ = 1.0 / a
        delt = summ
        for _ in range(1, 2000):
            ap += 1.0
            delt *= x / ap
            summ += delt
            if abs(delt) < abs(summ) * 1e-15:
                break
        p = summ * math.exp(-x + a * math.log(x) - math.lgamma(a))
        return max(0.0, min(1.0, 1.0 - p))
    else:
        tiny = 1e-300
        b = x + 1.0 - a
        c = 1.0 / tiny
        d = 1.0 / b
        h = d
        for i in range(1, 2000):
            an = -i * (i - a)
            b += 2.0
            d = an * d + b
            if abs(d) < tiny:
                d = tiny
            c = b + an / c
            if abs(c) < tiny:
                c = tiny
            d = 1.0 / d
            de = d * c
            h *= de
            if abs(de - 1.0) < 1e-15:
                break
        val = math.exp(-x + a * math.log(x) - math.lgamma(a)) * h
        return max(0.0, min(1.0, val))


def chi2_sf(x, df):
    return gammq(df / 2.0, x / 2.0)


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return 0.0
    return sxy / math.sqrt(sxx * syy)


def process_curve(p):
    b, r = find_curve(p)
    a = A
    pts = affine_points(p, a, b)
    assert len(pts) == r - 1, (p, len(pts), r)
    P = pts[0]
    # Sanity: P has order r
    assert mul_p(r, P, a, p) is None

    delta_map = {}
    viol_lin = 0
    viol_ward = 0
    max_xi = 0
    for (x0, y0) in pts:
        xi00 = r_torsion_x_shift(x0, y0, 0, 0, a, b, p, r)
        xi10 = r_torsion_x_shift(x0, y0, 1, 0, a, b, p, r)
        xi01 = r_torsion_x_shift(x0, y0, 0, 1, a, b, p, r)
        xi23 = r_torsion_x_shift(x0, y0, 2, 3, a, b, p, r)
        alpha = (xi10 - xi00) % p
        beta = (xi01 - xi00) % p
        delta23 = (xi23 - xi00) % p
        if delta23 != (2 * alpha + 3 * beta) % p:
            viol_lin += 1
        if (4 * a * alpha + 6 * b * beta) % p != (2 * x0) % p:
            viol_ward += 1
        dj = (3 * b * alpha - 2 * a * beta) % p
        delta_map[(x0, y0)] = dj
        max_xi = max(max_xi, xi00, xi10, xi01, xi23)

    # Evenness: delta_j(-Q) == delta_j(Q)
    viol_even = 0
    for (x0, y0) in pts:
        neg = (x0, (-y0) % p)
        if delta_map[neg] != delta_map[(x0, y0)]:
            viol_even += 1

    # Canonical half-group n = 1 .. (r-1)/2
    Mhalf = (r - 1) // 2
    ns = list(range(1, Mhalf + 1))
    djs = []
    Q = None
    for n in ns:
        Q = add_p(Q, P, a, p)
        assert Q is not None
        djs.append(delta_map[Q])

    rho = pearson(ns, djs)
    rho_thr = 3.0 / math.sqrt(Mhalf)
    rho_pass = abs(rho) <= rho_thr

    # 10 equal-width bins on [0, p)
    bins = [0] * 10
    for val in djs:
        idx = (10 * val) // p
        if idx >= 10:
            idx = 9
        bins[idx] += 1
    exp = Mhalf / 10.0
    chi2 = sum((c - exp) ** 2 / exp for c in bins)
    pval = chi2_sf(chi2, 9)
    chi2_pass = pval > 0.01

    return {
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "r_prime": is_prime(r),
        "n_affine": len(pts),
        "P": list(P),
        "max_xi": max_xi,
        "linearity_violations": viol_lin,
        "ward_violations": viol_ward,
        "evenness_violations": viol_even,
        "half_group_size": Mhalf,
        "rho": rho,
        "rho_threshold": rho_thr,
        "rho_pass": rho_pass,
        "bins": bins,
        "chi2": chi2,
        "chi2_pvalue": pval,
        "chi2_pass": chi2_pass,
    }


def main():
    curves = []
    for p in PRIMES:
        curves.append(process_curve(p))
    total_lin = sum(c["linearity_violations"] for c in curves)
    total_ward = sum(c["ward_violations"] for c in curves)
    total_even = sum(c["evenness_violations"] for c in curves)
    all_rho = all(c["rho_pass"] for c in curves)
    chi2_count = sum(1 for c in curves if c["chi2_pass"])
    supported = (total_lin == 0 and total_ward == 0 and total_even == 0
                 and all_rho and chi2_count >= 7)
    out = {
        "ok": True,
        "curves": curves,
        "total_linearity_violations": total_lin,
        "total_ward_violations": total_ward,
        "total_evenness_violations": total_even,
        "all_rho_pass": all_rho,
        "chi2_pass_count": chi2_count,
        "hypothesis_supported": supported,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
