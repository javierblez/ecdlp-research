#!/usr/bin/env python3
"""Fresh pure-Python verifier for T-9680.

Velu 3-isogeny iota_3 : E_b -> E_{-27b} on j=0 curves y^2 = x^3 + b.
Measures overlap between low-x interval factor bases F_i and iota_3(F_i)
against the random-map baseline, and the Pearson correlation of x(P)
with x(iota_3(P)) over all affine points.
"""
import json
import math


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else p - 1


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


def affine_points(p, b):
    pts = []
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else None
            if y is None:
                # Tonelli-Shanks fallback for p % 4 == 1
                q = p - 1
                s = 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while legendre(z, p) != p - 1:
                    z += 1
                m, c, t, r = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                while t != 1:
                    i, t2 = 0, t
                    while t2 != 1:
                        t2 = t2 * t2 % p
                        i += 1
                    bb = pow(c, 1 << (m - i - 1), p)
                    r = r * bb % p
                    c = bb * bb % p
                    t = t * c % p
                    m = i
                y = r
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def velu3(p, b, x, y):
    # iota_3(x,y) = ((x^3+4b)/x^2, y(x^3-8b)/x^3), kernel has x=0.
    x %= p
    y %= p
    if x == 0:
        return None
    x3 = x * x % p * x % p
    den2 = x * x % p
    den3 = den2 * x % p
    X = (x3 + 4 * b) % p * pow(den2, p - 2, p) % p
    Y = y * (x3 - 8 * b) % p * pow(den3, p - 2, p) % p
    return (X, Y)


def on_curve(p, b, pt):
    if pt is None:
        return False
    x, y = pt
    return (y * y - (x * x % p * x + b)) % p == 0


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    sxx = sum((a - mx) ** 2 for a in xs)
    syy = sum((b - my) ** 2 for b in ys)
    return sxy / math.sqrt(sxx * syy)


def main():
    curves = [
        (4003, 2, 4111),
        (8011, 14, 8191),
        (12043, 5, 11827),
        (16069, 2, 15823),
    ]
    results = []
    all_ok = True
    for idx, (p, b, r) in enumerate(curves, start=1):
        b2 = (-27 * b) % p
        E = affine_points(p, b)
        Ep = affine_points(p, b2)
        ok_orders = (len(E) + 1 == r and len(Ep) + 1 == r and is_prime(r) and r % 3 != 0)
        # Verify isogeny is a bijection on affine points (kernel x=0 is non-rational here).
        img = [velu3(p, b, x, y) for (x, y) in E]
        assert all(q is not None for q in img)
        ok_bijection = (len(set(img)) == len(E) and all(on_curve(p, b2, q) for q in img))
        ok_on_source = all(on_curve(p, b, pt) for pt in E)
        M = p // 10
        F = [pt for pt in E if 0 <= pt[0] < M]
        Fp = [pt for pt in Ep if 0 <= pt[0] < M]
        imgF = [velu3(p, b, x, y) for (x, y) in F]
        Fp_set = set(Fp)
        c = sum(1 for q in imgF if q in Fp_set)
        mu = len(F) * (len(Fp) / (r - 1))
        denom = math.sqrt(len(F) * (len(Fp) / (r - 1)) * (1 - len(Fp) / (r - 1)))
        z = (c - mu) / denom if denom > 0 else 0.0
        rho = pearson([pt[0] for pt in E], [velu3(p, b, pt[0], pt[1])[0] for pt in E])
        results.append({
            "curve": f"E{idx}",
            "p": p, "b": b, "b_prime": b2, "r": r,
            "order_ok": ok_orders, "bijection_ok": ok_bijection and ok_on_source,
            "M": M, "nF": len(F), "nFp": len(Fp),
            "overlap_c": c, "mu": mu, "z": z, "rho": rho,
            "abs_z_ge_3": abs(z) >= 3.0,
        })
        all_ok = all_ok and ok_orders and ok_bijection and ok_on_source
    n_ge = sum(1 for x in results if x["abs_z_ge_3"])
    verdict = "CONFIRMED" if n_ge >= 3 else "REFUTED"
    out = {
        "ok": all_ok,
        "verdict": verdict,
        "curves_with_abs_z_ge_3": n_ge,
        "threshold_curves_needed": 3,
        "curves": results,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()