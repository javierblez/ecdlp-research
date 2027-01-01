#!/usr/bin/env python3
"""
T-10824 verification: Z/p^2 Hensel-lift formal-group defect lambda_p(n)
on six certified non-anomalous prime-order elliptic curves.

Curve: E_p / F_p : y^2 = x^3 + x + b_p, with (p,b_p,r_p) in
  (1009,14,1013), (1511,22,1571), (2003,20,2083),
  (2503,97,2477), (3001,31,3067), (4001,27,4019).

For every n = 1..r_p-1, Q=[n]P is Hensel lifted to Q~=(x_n,y~_n) on
E~ / Z/p^2.  The formal-group lift defect is the E_1 coordinate of
[r]Q~.  Using the standard projective Weierstrass model
Y^2 Z = X^3 + X Z^2 + b Z^3 (x=X/Z, y=Y/Z), the point [r]Q~ has
Z = 0 mod p^2, X = 0 mod p, Y a unit, and after normalizing Y=1
lambda_p(n) = -X/p mod p.  This is exactly the task's (X:1:Z), Z=0 mod p^2,
X=0 mod p, lambda=-X/p convention.

The script verifies:
  * exact primality of p and r_p, #E_p(F_p)=r_p != p, and the canonical
    generator P_p (minimal x0, then the unique y0 in 1..(p-1)/2);
  * the exact Hensel lift equation for every n;
  * exact E_1 kernel membership Z=0 mod p^2, X=0 mod p, Y unit for [r]Q~;
  * exact antisymmetry lambda_p(r_p-n) = -lambda_p(n) mod p;
  * Pearson correlations with n (dlog) and lag-1, against M=200 seeded
    antisymmetric uniform null controls per curve, with pooled Stouffer Z.

Pure Python 3 standard library, deterministic, no network.
The final stdout line is a JSON object with "ok": true.
"""

import json
import math
import random
import time

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
A = 1
M_CONTROLS = 200
SEED_BASE = 20270101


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


def count_points(p, a, b):
    """#E(F_p) by Legendre summation."""
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def aff_add(P, Q, mod, a=A):
    """Affine addition on y^2 = x^3 + a*x + b over Z/mod."""
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, mod) % mod
    else:
        lam = (y2 - y1) * pow((x2 - x1) % mod, -1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def proj_add(P, Q, p2, a=A):
    """Projective addition in the standard Weierstrass model (x=X/Z, y=Y/Z)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 % p2 == 0:
        return Q
    if Z2 % p2 == 0:
        return P
    Aa = (X2 * Z1 - X1 * Z2) % p2
    Bb = (Y2 * Z1 - Y1 * Z2) % p2
    if Aa == 0:
        dx = (X1 * Z2 - X2 * Z1) % p2
        dy_same = (Y1 * Z2 - Y2 * Z1) % p2
        dy_neg = (Y1 * Z2 + Y2 * Z1) % p2
        if dx == 0 and dy_same == 0:
            return proj_double(P, p2, a)
        if dx == 0 and dy_neg == 0:
            return None
        raise RuntimeError("proj_add: A=0 non-opposite")
    A2 = Aa * Aa % p2
    A3 = A2 * Aa % p2
    Z1Z2 = Z1 * Z2 % p2
    X1Z2 = X1 * Z2 % p2
    X2Z1 = X2 * Z1 % p2
    Xsum = (X1Z2 + X2Z1) % p2
    Y1X2 = Y1 * X2 % p2
    Y2X1 = Y2 * X1 % p2
    X3 = (Aa * Bb % p2 * Bb % p2 * Z1Z2 - A3 * Xsum) % p2
    Y3 = (-Bb * Bb % p2 * Bb % p2 * Z1Z2
          + A2 * Bb * Xsum
          - A2 * Z1Z2 * ((Y1X2 - Y2X1) % p2)) % p2
    Z3 = A3 * Z1Z2 % p2
    return (X3, Y3, Z3)


def proj_double(P, p2, a=A):
    """Doubling in the standard Weierstrass model."""
    if P is None:
        return None
    X, Y, Z = P
    if Z % p2 == 0:
        return None
    Aa = 2 * Y * Z % p2
    Bb = (3 * X * X + a * Z * Z) % p2
    if Aa == 0:
        if Y % p2 == 0:
            return None
        raise RuntimeError("proj_double: A=0")
    A2 = Aa * Aa % p2
    A3 = A2 * Aa % p2
    X3 = (Aa * Bb % p2 * Bb % p2 * Z - 2 * X * A3) % p2
    Y3 = (3 * Bb * X * A2 - Bb * Bb % p2 * Bb % p2 * Z - Y * A3) % p2
    Z3 = A3 * Z % p2
    return (X3, Y3, Z3)


def mul_r(Qtilde_aff, r, p2, a=A):
    """Return [r]Q~ in projective coordinates via MSB-first double-and-add.

    All intermediate sums have scalar < r, hence reduction != O and are
    affine; the final sum (scalar r) is E_1 and proj_add handles it,
    producing Z=0 mod p^2, X=0 mod p, Y unit.
    """
    P = (Qtilde_aff[0] % p2, Qtilde_aff[1] % p2, 1)
    R = None
    for bit in bin(r)[2:]:
        if R is None:
            R = P
        else:
            R = proj_double(R, p2, a)
            if bit == "1":
                R = proj_add(R, P, p2, a)
    return R


def e1_lambda(R, p, p2):
    """lambda = -X/(pY) mod p for an E_1 point with Z=0 mod p^2."""
    X, Y, Z = R
    if Z % p2 != 0:
        raise ValueError("not E_1: Z not 0 mod p^2")
    if X % p != 0:
        raise ValueError("not E_1: X not 0 mod p")
    if Y % p == 0:
        raise ValueError("not E_1: Y not a unit")
    Xp = X * pow(Y, -1, p2) % p2
    if Xp % p != 0:
        raise ValueError("X/Y not 0 mod p")
    return (-Xp // p) % p


def hensel_y(x, y0, p, b, p2):
    """Naive x-preserving Hensel lift of y modulo p^2."""
    f = (x * x * x + x + b - y0 * y0) % p2
    delta = (f // p) * pow(2 * y0, -1, p) % p
    return (y0 + p * delta) % p2


def curve_data(p, b, r):
    """Certify order and canonical generator; return P0."""
    assert is_prime(p) and is_prime(r) and r != p
    order = count_points(p, A, b)
    assert order == r, (p, b, order, r)
    P0 = None
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        for y in range(1, (p + 1) // 2):
            if (y * y - rhs) % p == 0:
                P0 = (x, y)
                break
        if P0 is not None:
            break
    assert P0 is not None
    R = None
    Q = P0
    k = r
    while k:
        if k & 1:
            R = Q if R is None else aff_add(R, Q, p)
        Q = aff_add(Q, Q, p)
        k >>= 1
    assert R is None, (p, P0, R)
    return P0


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return 0.0
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return sxy / math.sqrt(sxx * syy)


def make_control(r, p, rng):
    """v[1..r-1] with v[r-n] = -v[n] mod p and v[n] uniform in F_p."""
    half = (r - 1) // 2
    v = [0] * (r + 1)
    for n in range(1, half + 1):
        val = rng.randrange(p)
        v[n] = val
        v[r - n] = (-val) % p
    return v[1:]


def compute_curve(p, b, r):
    p2 = p * p
    P0 = curve_data(p, b, r)
    x0, y0 = P0
    lams = []
    hensel_viol = 0
    kernel_viol = 0
    zero_final = 0
    Q = (x0, y0)  # [1]P mod p
    for n in range(1, r):
        xq, yq = Q
        ytil = hensel_y(xq, yq, p, b, p2)
        if (ytil * ytil - (xq * xq * xq + xq + b)) % p2 != 0:
            hensel_viol += 1
        Qtilde = (xq, ytil)
        R = mul_r(Qtilde, r, p2, A)
        if R is None:
            # [r]Q~ = O mod p^2, i.e. lambda = 0
            lam = 0
            zero_final += 1
        else:
            try:
                lam = e1_lambda(R, p, p2)
            except ValueError:
                kernel_viol += 1
                lam = 0
        lams.append(lam)
        Q = aff_add(Q, (x0, y0), p)

    asym_viol = sum(1 for n in range(1, r)
                    if lams[n - 1] != (-lams[r - n - 1]) % p)

    u = [(x - (p - 1) / 2.0) / p for x in lams]
    rho_dlog = pearson(list(range(1, r)), u)
    rho_lag1 = pearson(u[:-1], u[1:])  # n = 1..r-2

    rng = random.Random(SEED_BASE + p)
    ctrl_dlog = []
    ctrl_lag1 = []
    for _ in range(M_CONTROLS):
        v = make_control(r, p, rng)
        uc = [(x - (p - 1) / 2.0) / p for x in v]
        ctrl_dlog.append(pearson(list(range(1, r)), uc))
        ctrl_lag1.append(pearson(uc[:-1], uc[1:]))
    mean_dl = sum(ctrl_dlog) / len(ctrl_dlog)
    mean_lag = sum(ctrl_lag1) / len(ctrl_lag1)
    sd_dl = math.sqrt(sum((x - mean_dl) ** 2 for x in ctrl_dlog)
                      / (len(ctrl_dlog) - 1))
    sd_lag = math.sqrt(sum((x - mean_lag) ** 2 for x in ctrl_lag1)
                       / (len(ctrl_lag1) - 1))
    z_dl = (rho_dlog - mean_dl) / sd_dl if sd_dl > 0 else 0.0
    z_lag = (rho_lag1 - mean_lag) / sd_lag if sd_lag > 0 else 0.0

    return dict(
        p=p, b=b, r=r, P0=P0, lams=lams,
        hensel_violations=hensel_viol, kernel_violations=kernel_viol,
        antisymmetry_violations=asym_viol,
        rho_dlog=rho_dlog, rho_lag1=rho_lag1,
        z_dlog=z_dl, z_lag1=z_lag,
        null_mean_dlog=mean_dl, null_sd_dlog=sd_dl,
        null_mean_lag1=mean_lag, null_sd_lag1=sd_lag,
        zeros=sum(1 for x in lams if x == 0), zero_final=zero_final,
        max_lambda=max(lams),
    )


def main():
    t0 = time.time()
    results = [compute_curve(p, b, r) for p, b, r in CURVES]
    n_curves = len(results)
    max_abs_z = max(max(abs(d["z_dlog"]), abs(d["z_lag1"])) for d in results)
    Z_dlog = sum(d["z_dlog"] for d in results) / math.sqrt(n_curves)
    Z_lag1 = sum(d["z_lag1"] for d in results) / math.sqrt(n_curves)
    total_viol = sum(d["hensel_violations"] + d["kernel_violations"]
                     + d["antisymmetry_violations"] for d in results)
    total_points = sum(d["r"] - 1 for d in results)
    passed = (max_abs_z <= 3.0 and abs(Z_dlog) <= 2.5 and abs(Z_lag1) <= 2.5
              and total_viol == 0)
    out = {
        "ok": True,
        "task": "T-10824",
        "curves": [
            {
                "p": d["p"], "b": d["b"], "r": d["r"], "P0": list(d["P0"]),
                "points": d["r"] - 1,
                "hensel_violations": d["hensel_violations"],
                "kernel_violations": d["kernel_violations"],
                "antisymmetry_violations": d["antisymmetry_violations"],
                "zeros": d["zeros"],
                "zero_final": d["zero_final"],
                "max_lambda": d["max_lambda"],
                "rho_dlog": d["rho_dlog"],
                "rho_lag1": d["rho_lag1"],
                "z_dlog": d["z_dlog"],
                "z_lag1": d["z_lag1"],
                "null_mean_dlog": d["null_mean_dlog"],
                "null_sd_dlog": d["null_sd_dlog"],
                "null_mean_lag1": d["null_mean_lag1"],
                "null_sd_lag1": d["null_sd_lag1"],
            }
            for d in results
        ],
        "max_abs_z": max_abs_z,
        "Z_dlog": Z_dlog,
        "Z_lag1": Z_lag1,
        "total_points": total_points,
        "total_invariant_violations": total_viol,
        "controls_per_curve": M_CONTROLS,
        "seed_base": SEED_BASE,
        "verdict": "supports" if passed else "refutes",
        "runtime_s": round(time.time() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
