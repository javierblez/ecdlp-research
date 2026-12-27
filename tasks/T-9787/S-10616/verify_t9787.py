# Pure-stdlib verification of task T-9787.
# Computes, for each of the four benchmark curves, the exact population
# statistics of the p-adic doubling carry c(P) over all affine points,
# where c(P) = floor(x([2] tilde P) mod p^2 / p) and tilde P is the
# minimal Hensel lift of P modulo p^2.
# Prints a single JSON object on the last stdout line.

import json
import math
from fractions import Fraction

CURVES = [
    (4001, 1, 27, 4019),
    (8009, 1, 77, 7919),
    (12007, 1, 28, 12043),
    (16001, 1, 26, 15859),
]


def sqrt_mod_p(n, p):
    """Return a square root of n modulo prime p, or None."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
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
        i = 0
        t2 = t
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r if (r * r) % p == n else None


def affine_points(p, a, b):
    """All affine points (x, y) with x in [0, p) and y in [0, p)."""
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
            continue
        y = sqrt_mod_p(rhs, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def hensel_lift(x, y, p, a, b):
    """Minimal Hensel lift tilde P = (x, tilde_y) with tilde_y = y mod p."""
    m = p * p
    rhs = (x * x * x + a * x + b) % m
    inv = pow((2 * y) % m, -1, m)
    t = (y - (y * y - rhs) * inv) % m
    if (t * t - rhs) % m != 0:
        raise AssertionError("lift failed")
    if t % p != y % p:
        raise AssertionError("lift congruence failed")
    return t


def dbl_mod_p2(x, yt, p, a, b):
    """Doubling on tilde E over Z/p^2 Z; returns (x2, y2)."""
    m = p * p
    lam = ((3 * x * x + a) * pow((2 * yt) % m, -1, m)) % m
    x2 = (lam * lam - 2 * x) % m
    y2 = (lam * (x - x2) - yt) % m
    if (y2 * y2 - (x2 * x2 * x2 + a * x2 + b)) % m != 0:
        raise AssertionError("doubled point off curve")
    return x2, y2


def dbl_mod_p(x, y, p, a, b):
    """Doubling on E over F_p; returns (x2, y2)."""
    lam = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    if (y2 * y2 - (x2 * x2 * x2 + a * x2 + b)) % p != 0:
        raise AssertionError("F_p doubled point off curve")
    return x2, y2


def curve_stats(p, a, b, r):
    pts = affine_points(p, a, b)
    n = len(pts)
    if n != r - 1:
        raise AssertionError("order mismatch: %d vs %d" % (n, r - 1))
    xs = []
    cs = []
    lift_checks = 0
    dbl_checks = 0
    xmodp_checks = 0
    for (x, y) in pts:
        if y == 0:
            raise AssertionError("unexpected order-2 point")
        yt = hensel_lift(x, y, p, a, b)
        lift_checks += 1
        x2, y2 = dbl_mod_p2(x, yt, p, a, b)
        dbl_checks += 1
        c = x2 // p
        if not (0 <= c < p):
            raise AssertionError("bad carry digit")
        # cross-check: x2 mod p must equal x([2]P) mod p on E over F_p
        x2f, _ = dbl_mod_p(x, y, p, a, b)
        if x2 % p != x2f:
            raise AssertionError("lift/double x mismatch mod p")
        xmodp_checks += 1
        xs.append(x)
        cs.append(c)
    # exact statistics
    N = n
    xbar = Fraction(sum(xs), N)
    cbar = Fraction(sum(cs), N)
    cov = sum((Fraction(x) - xbar) * (Fraction(c) - cbar) for x, c in zip(xs, cs)) / N
    varx = sum((Fraction(x) - xbar) ** 2 for x in xs) / N
    varc = sum((Fraction(c) - cbar) ** 2 for c in cs) / N
    # |rho| > 3/sqrt(r)  <=>  cov^2 > (9/r) * varx * varc
    rho_ok = cov * cov > Fraction(9, r) * varx * varc
    # |z_mu| > 3  <=>  (cbar - mu)^2 > 9 * (p^2-1)/(12 N)
    mu = Fraction(p - 1, 2)
    zmu_num = (cbar - mu) * (cbar - mu) * 12 * N
    zmu_den = 9 * (p * p - 1)
    z_mu_ok = zmu_num > zmu_den
    rho = math.sqrt(float(varx) * float(varc))
    rho_val = float(cov) / rho if rho > 0 else 0.0
    z_mu = (float(cbar) - mu) / math.sqrt((p * p - 1) / (12 * N))
    z_rho = rho_val * math.sqrt(r)
    met = rho_ok or z_mu_ok
    return {
        "p": p, "a": a, "b": b, "r": r,
        "n": N, "lift_checks": lift_checks, "dbl_checks": dbl_checks,
        "xmodp_checks": xmodp_checks,
        "sum_c": sum(cs), "mean_c": float(cbar),
        "z_mu": z_mu, "rho": rho_val, "z_rho": z_rho,
        "rho_ok": bool(rho_ok), "z_mu_ok": bool(z_mu_ok),
        "met_threshold": bool(met),
    }


def main():
    out = {"ok": True, "curves": [], "curves_meeting": 0, "threshold_needed": 3}
    for (p, a, b, r) in CURVES:
        st = curve_stats(p, a, b, r)
        out["curves"].append(st)
        if st["met_threshold"]:
            out["curves_meeting"] += 1
    out["threshold_needed"] = 3
    out["verdict"] = "confirmed" if out["curves_meeting"] >= 3 else "refuted"
    print(json.dumps(out))


if __name__ == "__main__":
    main()
