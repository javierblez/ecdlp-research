"""Verification script for task T-10579.

Deterministically builds the six non-anomalous prime-order curves
E : y^2 = x^3 + a x + b over F_p (a = 1), with the minimal b >= 1 for
which the curve is nonsingular and |E(F_p)| = r is prime and r != p.
For each curve, P is the point of minimal x with 0 < y < p/2.  For every
n in 1..r-1 the Hensel lift of Q = nP to Z/p^2 is used to define
L(nP) := -((x_1 - x_Q)/p) / (2 y_Q) mod p, where (x_1, y_1) is the
point (r-1) * (lift of Q) in E(Z/p^2).  The script checks the task
criteria (lift conditions, negation antisymmetry, per-curve z_lin,
z_lag1 and M_Smart thresholds, pooled Stouffer Z values) and prints a
single JSON object on the final stdout line.

Pure Python 3 standard library only.
"""

import json
import math

PS = [503, 601, 701, 809, 907, 1009]
A_CONST = 1


# ---------------------------------------------------------------- number theory

def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def sqrt_table(p):
    """Map rhs -> list of y with y^2 = rhs mod p."""
    table = {}
    for y in range(p):
        table.setdefault(y * y % p, []).append(y)
    return table


def curve_points(p, b, table):
    pts = []
    for x in range(p):
        rhs = (x * x * x + A_CONST * x + b) % p
        for y in table.get(rhs, []):
            pts.append((x, y))
    return pts


def curve_order(p, b, table):
    n = 1
    for x in range(p):
        rhs = (x * x * x + A_CONST * x + b) % p
        n += len(table.get(rhs, []))
    return n


def find_curve(p):
    """Minimal b >= 1 with nonsingular and prime order r != p."""
    for b in range(1, 500):
        if (4 * A_CONST ** 3 + 27 * b * b) % p == 0:
            continue
        r = curve_order(p, b, sqrt_table(p))
        if is_prime(r) and r != p:
            # Minimality: no smaller b is nonsingular with prime order r != p.
            for bp in range(1, b):
                if (4 * A_CONST ** 3 + 27 * bp * bp) % p == 0:
                    continue
                rp = curve_order(p, bp, sqrt_table(p))
                assert not (is_prime(rp) and rp != p)
            return b, r
    raise RuntimeError("no curve found for p=%d" % p)


# ------------------------------------------------------- elliptic curve over Z/m

def inv_mod(a, m):
    return pow(a % m, -1, m)


def ec_add(P, Q, a, m):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % m == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv_mod(2 * y1, m) % m
    else:
        lam = ((y2 - y1) % m) * inv_mod((x2 - x1) % m, m) % m
    x3 = (lam * lam - x1 - x2) % m
    y3 = (lam * (x1 - x3) - y1) % m
    return (x3, y3)


def ec_mul(k, P, a, m):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, m)
        Q = ec_add(Q, Q, a, m)
        k >>= 1
    return R


# ------------------------------------------------------------------- p-adic lift

def lift_point(Q, a, b, p):
    """Hensel lift of the affine F_p point Q to Z/p^2, y~ = y mod p."""
    x, y = Q
    m = p * p
    f = (x * x * x + a * x + b) % m
    c = ((f - y * y) // p) % p
    t = c * inv_mod(2 * y % p, p) % p
    return (x % m, (y + p * t) % m)


def lift_residue(Q, r, a, b, p):
    """Return L(Q) for Q = nP.

    Computes (x1, y1) = (r-1) * lift(Q) in E(Z/p^2) and returns
    L = -((x1 - x_Q)/p) / (2 y_Q) mod p.
    """
    x, y = Q
    Qt = lift_point(Q, a, b, p)
    S = ec_mul(r - 1, Qt, a, p * p)
    x1, y1 = S
    # Task criteria: x_1 = x_Q mod p, y_1 = -y_Q mod p, point on the lift curve.
    assert x1 % p == x % p
    assert y1 % p == (-y) % p
    assert (y1 * y1 - (x1 * x1 * x1 + a * x1 + b)) % (p * p) == 0
    d = (x1 - x) % (p * p)
    assert d % p == 0
    alpha = (d // p) % p
    L = (-alpha) * inv_mod(2 * y % p, p) % p
    return L


# ------------------------------------------------------------------- statistics

def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return None
    return sxy / math.sqrt(sxx * syy)


def max_smart_character_sum(L, ns, p):
    import cmath
    w = [cmath.exp(2j * math.pi * k / p) for k in range(p)]
    N = len(ns)
    best = 0.0
    for c in range(p):
        s = 0j
        for n in ns:
            s += w[(L[n] - c * n) % p]
        v = abs(s) / math.sqrt(N)
        if v > best:
            best = v
    return best


# ------------------------------------------------------------------- per curve

def compute_curve(p):
    table = sqrt_table(p)
    b, r = find_curve(p)
    pts = curve_points(p, b, table)
    # P: minimal x among points with 0 < y < p/2
    cands = sorted(pt for pt in pts if 0 < pt[1] < p // 2)
    P = cands[0]
    assert ec_mul(r, P, A_CONST, p) is None  # P has order r
    assert all(not (0 < y < p // 2) for (x, y) in pts if x < P[0])
    N = (r - 1) // 2
    L = {}
    for n in range(1, r):
        Q = ec_mul(n, P, A_CONST, p)
        L[n] = lift_residue(Q, r, A_CONST, b, p)
    # Antisymmetry: L((r-n)P) = -L(nP) for 1 <= n <= N
    violations = sum(1 for n in range(1, N + 1) if L[(r - n) % r] != (-L[n]) % p)
    ns = list(range(1, N + 1))
    Ls = [L[n] for n in ns]
    c_lin = pearson(ns, Ls)
    z_lin = math.sqrt(N - 1) * c_lin
    xs_lag = [L[n] for n in range(1, N)]
    ys_lag = [L[n + 1] for n in range(1, N)]
    c_lag = pearson(xs_lag, ys_lag)
    z_lag1 = math.sqrt(N - 1) * c_lag
    M = max_smart_character_sum(L, ns, p)
    limit = math.sqrt(math.log(p) + 12)
    return {
        "p": p,
        "b": b,
        "r": r,
        "N": N,
        "P": P,
        "z_lin": z_lin,
        "z_lag1": z_lag1,
        "M_Smart": M,
        "M_limit": limit,
        "antisymmetry_violations": violations,
    }


def main():
    curves = [compute_curve(p) for p in PS]
    # Pooled Stouffer: per-curve score z_i, pooled Z = sum(z_i) / sqrt(m).
    m = len(curves)
    pooled = {}
    for key in ("z_lin", "z_lag1"):
        zs = [c[key] for c in curves]
        pooled[key] = sum(zs) / math.sqrt(m)
    checks = {
        "antisymmetry_zero_violations": all(c["antisymmetry_violations"] == 0 for c in curves),
        "per_curve_z_lin_abs_le_3": all(abs(c["z_lin"]) <= 3.0 for c in curves),
        "per_curve_z_lag1_abs_le_3": all(abs(c["z_lag1"]) <= 3.0 for c in curves),
        "per_curve_M_Smart_le_sqrt_ln_p_plus_12": all(c["M_Smart"] <= c["M_limit"] for c in curves),
        "pooled_abs_le_2_5": all(abs(pooled[k]) <= 2.5 for k in ("z_lin", "z_lag1")),
    }
    out = {
        "ok": True,
        "task": "T-10579",
        "curves": curves,
        "pooled": pooled,
        "checks": checks,
        "hypothesis": "supported" if all(checks.values()) else "refuted",
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
