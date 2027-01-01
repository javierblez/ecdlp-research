#!/usr/bin/env python3
"""T-10866: Larger-control replication of bivariate modular LLL rho statistics.

Replicates the exact-rational delta=3/4 LLL bivariate modular linear-relation
experiment of T-10819 on the six prime-order curves y^2 = x^3 + x + b over F_p
with (p, b, r) = {(1009,14,1013),(1511,22,1571),(2003,20,2083),(2503,97,2477),
(3001,31,3067),(4001,27,4019)}, using the same minimal base point per curve,
M=40 targets n_m = floor(m*r/41), k = 5(m-1)+i, and 7x7 lattice rows
p*e_i, (t1..t5,1,0), (u1..u5,0,1), with K=800 deterministic uniform controls
per curve seeded by random.Random(20270101 + p).

Every one of the 5040 lattices is checked exactly (Fraction Gram-Schmidt):
unimodular determinant |det| = p^5, modular congruences v_i = v_6*t_i + v_7*u_i
(mod p), size reduction |mu| <= 1/2, Lovasz, and ||b1||^2 <= 8*p^(10/7).

Per-curve Welch z_p and pooled Stouffer Z_pool = (1/sqrt(6)) * sum z_p are
reported for rho = ||b1|| / p^(5/7); decision thresholds max|z_p| <= 3.0 and
|Z_pool| <= 2.5. The p=2003 z_p is compared against the T-10819 value +2.2039.

Pure standard library; deterministic seeding; completes in well under 120 s.
"""
import json
import math
import random
import sys
from fractions import Fraction

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
A = 1
M = 40          # targets n_m = floor(m*r/41), m = 1..40
K = 800         # deterministic uniform controls per curve (4x the T-10819 count)
CTRL_SEED_BASE = 20270101
DELTA = Fraction(3, 4)
T10819_Z_2003 = 2.2039459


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
    rr = pow(a, (p - 1) // 2, p)
    return 1 if rr == 1 else -1


def point_count(p, a, b):
    total = p + 1
    for x in range(p):
        total += legendre((x * x * x + a * x + b) % p, p)
    return total


def sqrt_mod_prime(n, p):
    n %= p
    if n == 0:
        return [0]
    if pow(n, (p - 1) // 2, p) != 1:
        return []
    if p % 4 == 3:
        root = pow(n, (p + 1) // 4, p)
        return [root, (-root) % p]
    # Tonelli-Shanks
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
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return [r, (-r) % p]


def min_point(p, a, b):
    # minimal x >= 0, then minimal nonnegative y
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        roots = sqrt_mod_prime(rhs, p)
        if roots:
            return (x, min(roots))
    raise RuntimeError("no point found on curve")


def ec_add(P, Q, a, p):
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


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def gram_schmidt(B):
    n = len(B)
    Bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    norm = [Fraction(0) for _ in range(n)]
    for i in range(n):
        vi = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][t]) * Bstar[j][t] for t in range(n))
            mu[i][j] = num / norm[j]
            for t in range(n):
                vi[t] -= mu[i][j] * Bstar[j][t]
        Bstar.append(vi)
        norm[i] = sum(vi[t] * vi[t] for t in range(n))
        if norm[i] == 0:
            raise RuntimeError("dependent basis")
    return Bstar, mu, norm


def nearest_int(fr):
    return math.floor(fr + Fraction(1, 2))


def lll_exact(B, delta=DELTA):
    n = len(B)
    B = [list(map(int, row)) for row in B]
    _, mu, norm = gram_schmidt(B)
    k = 1
    steps = 0
    half = Fraction(1, 2)
    while k < n:
        steps += 1
        if steps > 100000:
            raise RuntimeError("LLL step limit exceeded")
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = nearest_int(mu[k][j])
                B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                for l in range(j):
                    mu[k][l] -= q * mu[j][l]
                mu[k][j] -= q
        if norm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            _, mu, norm = gram_schmidt(B)
            k = max(k - 1, 1)
    return B


def gram_schmidt_float(B):
    n = len(B)
    Bstar = []
    mu = [[0.0] * n for _ in range(n)]
    norm = [0.0] * n
    for i in range(n):
        vi = [float(x) for x in B[i]]
        for j in range(i):
            num = sum(float(B[i][t]) * Bstar[j][t] for t in range(n))
            mu[i][j] = num / norm[j]
            m = mu[i][j]
            for t in range(n):
                vi[t] -= m * Bstar[j][t]
        Bstar.append(vi)
        norm[i] = sum(v * v for v in vi)
        if norm[i] <= 0.0:
            raise RuntimeError("dependent basis (float)")
    return Bstar, mu, norm


def lll_float(B, delta=0.75):
    n = len(B)
    B = [list(map(int, row)) for row in B]
    _, mu, norm = gram_schmidt_float(B)
    k = 1
    steps = 0
    while k < n:
        steps += 1
        if steps > 100000:
            raise RuntimeError("LLL step limit exceeded")
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = math.floor(mu[k][j] + 0.5)
                if q != 0:
                    B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                    for l in range(j):
                        mu[k][l] -= q * mu[j][l]
                    mu[k][j] -= q
        if norm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            _, mu, norm = gram_schmidt_float(B)
            k = max(k - 1, 1)
    return B


def det_int(B):
    n = len(B)
    Mx = [[Fraction(x) for x in row] for row in B]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for rr in range(i, n):
            if Mx[rr][i] != 0:
                piv = rr
                break
        if piv is None:
            return 0
        if piv != i:
            Mx[i], Mx[piv] = Mx[piv], Mx[i]
            det = -det
        det *= Mx[i][i]
        inv = Mx[i][i]
        for rr in range(i + 1, n):
            f = Mx[rr][i] / inv
            if f != 0:
                for c in range(i, n):
                    Mx[rr][c] -= f * Mx[i][c]
    assert det.denominator == 1
    return int(det)


def build_basis(t, u, p):
    B = []
    for i in range(5):
        row = [0] * 7
        row[i] = p
        B.append(row)
    B.append(list(t) + [1, 0])
    B.append(list(u) + [0, 1])
    return B


def check_reduced(Bred, t, u, p):
    """Return (violation_descriptions, ||b1||^2) for one reduced basis."""
    d = det_int(Bred)
    violations = []
    if abs(d) != p ** 5:
        violations.append("det")
    for row in Bred:
        for i in range(5):
            if (row[i] - row[5] * t[i] - row[6] * u[i]) % p != 0:
                violations.append("congruence")
                break
    _, mu, norm = gram_schmidt(Bred)
    for i in range(7):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                violations.append("size")
    for i in range(1, 7):
        if norm[i] < (DELTA - mu[i][i - 1] * mu[i][i - 1]) * norm[i - 1]:
            violations.append("lovasz")
    b1sq = sum(x * x for x in Bred[0])
    bound = 8.0 * (p ** (10.0 / 7.0))
    if b1sq > bound * (1 + 1e-12):
        violations.append("first_vector_bound")
    return violations, b1sq


def welch_z(xs, ys):
    nx, ny = len(xs), len(ys)
    mx = sum(xs) / nx
    my = sum(ys) / ny
    vx = sum((x - mx) ** 2 for x in xs) / (nx - 1)
    vy = sum((y - my) ** 2 for y in ys) / (ny - 1)
    se = math.sqrt(vx / nx + vy / ny)
    return (mx - my) / se


def main():
    results = {}
    total_violations = 0
    fallbacks = 0
    all_curves_ok = True
    zs = {}
    per_curve = {}
    for (p, b, r) in CURVES:
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        cnt = point_count(p, A, b)
        cnt_ok = (cnt == r)
        P = min_point(p, A, b)
        p_on = on_curve(P, A, b, p)
        p_order = ec_mul(r, P, A, p) is None
        # confirm P is the lexicographically minimal (x, then y) point on E(F_p)
        minimal_ok = True
        for x in range(p):
            roots = sqrt_mod_prime((x * x * x + A * x + b) % p, p)
            if roots:
                y = min(roots)
                minimal_ok = ((x, y) == P)
                break
        curve_ok = p_prime and r_prime and cnt_ok and p_on and p_order and minimal_ok
        if not curve_ok:
            all_curves_ok = False

        curve_rhos = []
        control_rhos = []
        n_fail = 0
        rho_den = p ** (5.0 / 7.0)

        # Curve lattices: m = 1..40, k = 5(m-1)+i, i = 1..5
        for m in range(1, M + 1):
            n_m = (m * r) // 41
            Q = ec_mul(n_m, P, A, p)
            if not on_curve(Q, A, b, p):
                n_fail += 1
            t = []
            u = []
            for i in range(1, 6):
                k = 5 * (m - 1) + i
                Rp = ec_mul(k, P, A, p)
                Rq = ec_mul(k, Q, A, p)
                if Rp is None or Rq is None:
                    n_fail += 1
                    t.append(0)
                    u.append(0)
                else:
                    t.append(Rp[0])
                    u.append(Rq[0])
            B = build_basis(t, u, p)
            Bred = lll_float(B)
            viols, b1sq = check_reduced(Bred, t, u, p)
            if viols:
                fallbacks += 1
                Bred = lll_exact(B, DELTA)
                viols, b1sq = check_reduced(Bred, t, u, p)
            if viols:
                total_violations += 1
            curve_rhos.append(math.sqrt(b1sq) / rho_den)

        # Control lattices: deterministic uniform tuples in F_p^5 x F_p^5
        rng = random.Random(CTRL_SEED_BASE + p)
        for c in range(K):
            t = [rng.randrange(p) for _ in range(5)]
            u = [rng.randrange(p) for _ in range(5)]
            B = build_basis(t, u, p)
            Bred = lll_float(B)
            viols, b1sq = check_reduced(Bred, t, u, p)
            if viols:
                fallbacks += 1
                Bred = lll_exact(B, DELTA)
                viols, b1sq = check_reduced(Bred, t, u, p)
            if viols:
                total_violations += 1
            control_rhos.append(math.sqrt(b1sq) / rho_den)

        z = welch_z(curve_rhos, control_rhos)
        zs[str(p)] = z
        cm = sum(curve_rhos) / len(curve_rhos)
        ctm = sum(control_rhos) / len(control_rhos)
        per_curve[str(p)] = {
            "p": p, "b": b, "r": r,
            "p_prime": p_prime, "r_prime": r_prime,
            "point_count": cnt, "count_matches": cnt_ok,
            "P": list(P), "P_on_curve": p_on, "P_order_r": p_order,
            "P_minimal": minimal_ok,
            "target_orbit_failures": n_fail,
            "curve_mean_rho": cm,
            "control_mean_rho": ctm,
            "curve_std_rho": (sum((x - cm) ** 2 for x in curve_rhos) / (len(curve_rhos) - 1)) ** 0.5,
            "control_std_rho": (sum((x - ctm) ** 2 for x in control_rhos) / (len(control_rhos) - 1)) ** 0.5,
            "welch_z": z,
            "n_curve": len(curve_rhos),
            "n_control": len(control_rhos),
        }

    Z_pool = sum(zs.values()) / math.sqrt(len(CURVES))
    max_abs_z = max(abs(z) for z in zs.values())
    supported = all_curves_ok and total_violations == 0 and max_abs_z <= 3.0 and abs(Z_pool) <= 2.5
    verdict = "supports" if supported else "refutes"
    z2003 = zs.get("2003")
    out = {
        "ok": True,
        "outcome": verdict,
        "task": "T-10866",
        "curves_certified": all_curves_ok,
        "total_lattices": 6 * (M + K),
        "total_violations": total_violations,
        "exact_fallback_count": fallbacks,
        "max_abs_z": max_abs_z,
        "Z_pool": Z_pool,
        "z_by_p": zs,
        "z_2003": z2003,
        "z_2003_t10819": T10819_Z_2003,
        "z_2003_delta": (z2003 - T10819_Z_2003) if z2003 is not None else None,
        "thresholds": {"max_abs_z": 3.0, "Z_pool": 2.5},
        "max_abs_z_ok": max_abs_z <= 3.0,
        "Z_pool_ok": abs(Z_pool) <= 2.5,
        "supported": supported,
        "per_curve": per_curve,
    }
    print(json.dumps(out, sort_keys=True))
    print("SUMMARY", json.dumps({
        "outcome": verdict, "curves_certified": all_curves_ok,
        "total_violations": total_violations, "max_abs_z": max_abs_z,
        "Z_pool": Z_pool, "z_2003": z2003}), file=sys.stderr)
    for p in sorted(zs, key=int):
        print("p=%s z=%.6f curve_mean=%.6f control_mean=%.6f" % (
            p, zs[p], per_curve[p]["curve_mean_rho"], per_curve[p]["control_mean_rho"]),
            file=sys.stderr)


if __name__ == "__main__":
    main()
