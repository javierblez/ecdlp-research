#!/usr/bin/env python3
"""T-10330: Census of rational Velu 3-isogenies on prime-order curves E/F_p.

Computes exact quarter-field x-coordinate interval overlaps and tests the
hypergeometric random-bijection null. Pure standard library only.
"""
import json
import random
import sys

SEED = 10330
TARGET_K = 24
P_MIN, P_MAX = 1009, 8009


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


def primes_in_range(lo, hi):
    return [n for n in range(lo, hi + 1) if is_prime(n)]


def inv(a, p):
    return pow(a % p, p - 2, p)


def qr_set(p):
    # nonzero quadratic residues
    return {i * i % p for i in range(1, p)}


def curve_order(a, b, p, qr):
    # E: y^2 = x^3 + a x + b over F_p
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            cnt += 1  # 2-torsion (not present for prime odd order)
        elif rhs in qr:
            cnt += 2
    return cnt


def is_on_curve(x, y, a, b, p):
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def velu_params(a, b, x0, p):
    v = (6 * x0 * x0 + 2 * a) % p
    u = (4 * ((x0 * x0 % p * x0 + a * x0 + b) % p)) % p
    w = (u + x0 * v) % p
    ap = (a - 5 * v) % p
    bp = (b - 7 * w) % p
    return v, u, w, ap, bp


def phi_x(x, x0, v, u, p):
    d = (x - x0) % p
    di = inv(d, p)
    return (x + v * di + u * di % p * di) % p


def phi_y(x, y, x0, v, u, p):
    d = (x - x0) % p
    di = inv(d, p)
    fac = (1 - v * di % p * di - 2 * u * di % p * di % p * di) % p
    return y * fac % p


def rational_3isogeny_curve(p, x0, a):
    """Choose b so that psi_3(x0) = 3x0^4 + 6a x0^2 + 12b x0 - a^2 = 0."""
    b = (a * a - 3 * pow(x0, 4, p) - 6 * a * x0 * x0) % p
    b = b * inv(12 * x0, p) % p
    return a, b


def xcoord_set(a, b, p, qr, lim=None):
    """Affine x in [0, lim) or all of F_p whose rhs is a nonzero square."""
    rng = range(p) if lim is None else range(lim)
    out = set()
    for x in rng:
        rhs = (x * x % p * x + a * x + b) % p
        if rhs != 0 and rhs in qr:
            out.add(x)
    return out


def discover_curves(rng, primes, target_k):
    curves = []
    used_p = set()
    for p in primes:
        if len(curves) >= target_k:
            break
        qr = qr_set(p)
        attempts = 0
        found = False
        while attempts < 400 and not found:
            attempts += 1
            x0 = rng.randrange(1, p)
            a = rng.randrange(p)
            a, b = rational_3isogeny_curve(p, x0, a)
            if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                continue
            r = curve_order(a, b, p, qr)
            if r <= 3 or not is_prime(r):
                continue
            y02 = (x0 * x0 % p * x0 + a * x0 + b) % p
            # For prime order r>3 the 3-torsion x0 must have nonsquare rhs.
            if y02 == 0 or y02 in qr:
                continue
            curves.append({
                "p": p, "a": a, "b": b, "r": r, "x0": x0,
                "y0_sq": y02,
            })
            used_p.add(p)
            found = True
    return curves


def verify_curve(curve, rng):
    p, a, b, r, x0 = (curve[k] for k in ("p", "a", "b", "r", "x0"))
    qr = qr_set(p)
    v, u, w, ap, bp = velu_params(a, b, x0, p)

    # 1) Curve validity and group order preservation.
    assert (4 * pow(ap, 3, p) + 27 * bp * bp) % p != 0
    rp = curve_order(ap, bp, p, qr)
    assert rp == r, (rp, r)

    # 2) Full x-coordinate bijection check over F_p.
    xe = xcoord_set(a, b, p, qr)
    xep = xcoord_set(ap, bp, p, qr)
    M = (r - 1) // 2
    assert len(xe) == M and len(xep) == M
    img = set()
    for x in xe:
        xp = phi_x(x, x0, v, u, p)
        img.add(xp)
    assert img == xep, "x-coordinate map is not a bijection"

    # 3) Random point homomorphism and discrete-log preservation tests.
    # Deterministic point construction: find sqrt via Tonelli-Shanks.
    def mod_sqrt(n, p):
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
        m, c, t, rr = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
        while t != 1:
            i, t2 = 0, t
            while t2 != 1:
                t2 = t2 * t2 % p
                i += 1
            bb = pow(c, 1 << (m - i - 1), p)
            m, c = i, bb * bb % p
            t, rr = t * c % p, rr * bb % p
        return rr

    # Pick deterministic base point P from smallest x-coordinate.
    P = None
    for x in sorted(xe):
        rhs = (x * x % p * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None and is_on_curve(x, y, a, b, p):
            P = (x, y)
            break
    assert P is not None
    assert ec_mul(r, P, a, p) is None
    assert ec_mul(1, P, a, p) == P

    # Velu y map: y*(1 - v/d^2 - 2u/d^3), d = x - x0.
    def phi_point(Q):
        x, y = Q
        xp = phi_x(x, x0, v, u, p)
        yp = phi_y(x, y, x0, v, u, p)
        return (xp, yp)

    phiP = phi_point(P)
    assert is_on_curve(phiP[0], phiP[1], ap, bp, p)
    assert ec_mul(r, phiP, ap, p) is None

    dlog_checks = 0
    for _ in range(3):
        k = rng.randrange(1, r)
        Q = ec_mul(k, P, a, p)
        assert Q is not None
        phiQ = phi_point(Q)
        assert is_on_curve(phiQ[0], phiQ[1], ap, bp, p)
        assert phiQ == ec_mul(k, phiP, ap, p), "DLP not preserved"
        # homomorphism test
        k2 = rng.randrange(1, r)
        R = ec_mul(k2, P, a, p)
        phiR = phi_point(R)
        phiSum = phi_point(ec_add(Q, R, a, p))
        assert phiSum == ec_add(phiQ, phiR, ap, p)
        dlog_checks += 1

    # Non-square kernel check.
    y02 = (x0 * x0 % p * x0 + a * x0 + b) % p
    assert pow(y02, (p - 1) // 2, p) == p - 1

    return {
        "p": p, "a": a, "b": b, "r": r, "x0": x0,
        "a_prime": ap, "b_prime": bp,
        "order_preserved": True, "x_bijection": True,
        "dlog_checks": dlog_checks,
    }


def overlap_stats(curve):
    p, a, b, r, x0 = (curve[k] for k in ("p", "a", "b", "r", "x0"))
    qr = qr_set(p)
    v, u, w, ap, bp = velu_params(a, b, x0, p)
    B = p // 4
    SE = xcoord_set(a, b, p, qr, lim=B)
    SEp = xcoord_set(ap, bp, p, qr, lim=B)
    M = (r - 1) // 2
    img = {phi_x(x, x0, v, u, p) for x in SE}
    X = len(img & SEp)
    n1, n2 = len(SE), len(SEp)
    mu = n1 * n2 / M
    var = n1 * n2 * (M - n1) * (M - n2) / (M * M * (M - 1))
    sigma = var ** 0.5
    z = (X - mu) / sigma
    return {
        "p": p, "r": r, "B": B, "M": M,
        "n_E": n1, "n_Eprime": n2, "X": X,
        "mu": mu, "sigma": sigma, "z": z,
    }


def main():
    rng = random.Random(SEED)
    primes = primes_in_range(P_MIN, P_MAX)
    curves = discover_curves(rng, primes, TARGET_K)
    assert len(curves) >= 20, "not enough curves"

    verified = []
    for c in curves:
        verified.append(verify_curve(c, rng))

    stats = [overlap_stats(c) for c in curves]
    K = len(stats)
    zs = [s["z"] for s in stats]
    Z_pool = sum(zs) / (K ** 0.5)
    outliers = sum(1 for z in zs if abs(z) > 3.0)
    outlier_rate = outliers / K
    mean_z = sum(zs) / K if K else 0.0
    var_z = sum((z - mean_z) ** 2 for z in zs) / K if K else 0.0

    result = {
        "seed": SEED,
        "K": K,
        "all_verified": True,
        "distinct_p": len({c["p"] for c in curves}),
        "distinct_curves": len({(c["p"], c["a"], c["b"]) for c in curves}),
        "pooled_Z": Z_pool,
        "abs_pooled_Z_le_3": abs(Z_pool) <= 3.0,
        "outliers_abs_z_gt_3": outliers,
        "outlier_rate": outlier_rate,
        "outlier_rate_le_0_05": outlier_rate <= 0.05,
        "min_z": min(zs),
        "max_z": max(zs),
        "mean_z": mean_z,
        "empirical_var_z": var_z,
        "curves": [
            {
                "p": c["p"], "a": c["a"], "b": c["b"], "r": c["r"],
                "x0": c["x0"],
                "a_prime": velu_params(c["a"], c["b"], c["x0"], c["p"])[3],
                "b_prime": velu_params(c["a"], c["b"], c["x0"], c["p"])[4],
            }
            for c in curves
        ],
        "sample_stats": [
            {
                "p": s["p"], "r": s["r"], "B": s["B"], "M": s["M"],
                "n_E": s["n_E"], "n_Eprime": s["n_Eprime"],
                "X": s["X"], "mu": round(s["mu"], 6),
                "sigma": round(s["sigma"], 6), "z": round(s["z"], 6),
            }
            for s in stats
        ],
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
