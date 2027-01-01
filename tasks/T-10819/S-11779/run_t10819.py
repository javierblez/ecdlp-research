#!/usr/bin/env python3
"""T-10819: bivariate modular linear-relation LLL pseudorandomness test.

Pure standard library. Exact rational delta=3/4 LLL via Fraction Gram-Schmidt.
"""
import json
import math
import random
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
M = 40
K = 200
DELTA = Fraction(3, 4)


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
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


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
        r = pow(n, (p + 1) // 4, p)
        return [r, (-r) % p]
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
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        roots = sqrt_mod_prime(rhs, p)
        if roots:
            y = min(roots)
            return (x, y)
    raise RuntimeError("no point found")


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
            # <b_i, b*_j> / <b*_j, b*_j>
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
    # floor(fr + 1/2), guarantees |fr - q| <= 1/2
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
        # Size-reduce b_k against b_{k-1}, ..., b_0.
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = nearest_int(mu[k][j])
                B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                # b*_k is unchanged; update the k-th row of mu.
                for l in range(j):
                    mu[k][l] -= q * mu[j][l]
                mu[k][j] -= q
        # Lovasz condition.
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
    """Fast floating-point LLL; output is always verified exactly afterwards."""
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
        for r in range(i, n):
            if Mx[r][i] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            Mx[i], Mx[piv] = Mx[piv], Mx[i]
            det = -det
        det *= Mx[i][i]
        inv = Mx[i][i]
        for r in range(i + 1, n):
            f = Mx[r][i] / inv
            if f != 0:
                for c in range(i, n):
                    Mx[r][c] -= f * Mx[i][c]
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
    """Return list of violation descriptions for one reduced basis."""
    v = []
    d = det_int(Bred)
    if abs(d) != p ** 5:
        v.append("det")
    # congruence for every row
    for row in Bred:
        for i in range(5):
            if (row[i] - row[5] * t[i] - row[6] * u[i]) % p != 0:
                v.append("congruence")
                break
    _, mu, norm = gram_schmidt(Bred)
    for i in range(7):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                v.append("size")
    for i in range(1, 7):
        if norm[i] < (DELTA - mu[i][i - 1] * mu[i][i - 1]) * norm[i - 1]:
            v.append("lovasz")
    # first-vector bound ||b1|| <= 2^(3/2) p^(5/7)
    # square both sides: ||b1||^2 <= 8 * p^(10/7)
    b1sq = sum(x * x for x in Bred[0])
    bound = 8.0 * (p ** (10.0 / 7.0))
    if b1sq > bound * (1 + 1e-12):
        v.append("first_vector_bound")
    return v, sum(x * x for x in Bred[0])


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
    for (p, b, r) in CURVES:
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        cnt = point_count(p, A, b)
        cnt_ok = (cnt == r)
        P = min_point(p, A, b)
        p_on = on_curve(P, A, b, p)
        p_order = ec_mul(r, P, A, p) is None
        # verify P is the lexicographically minimal (x, then min y) point
        minimal_ok = True
        seen = False
        for x in range(p):
            roots = sqrt_mod_prime((x * x * x + A * x + b) % p, p)
            if roots:
                y = min(roots)
                if (x, y) == P:
                    seen = True
                    break
                else:
                    minimal_ok = False
                    break
        curve_ok = p_prime and r_prime and cnt_ok and p_on and p_order and minimal_ok
        if not curve_ok:
            all_curves_ok = False

        curve_rhos = []
        control_rhos = []
        violations = []
        n_fail = 0
        rho_den = p ** (5.0 / 7.0)

        # Curve lattices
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
                violations.append((p, "curve", m, viols))
                total_violations += 1
            curve_rhos.append(math.sqrt(b1sq) / rho_den)

        # Control lattices: deterministic per-curve seed
        rng = random.Random(10819000 + p)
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
                violations.append((p, "control", c, viols))
                total_violations += 1
            control_rhos.append(math.sqrt(b1sq) / rho_den)

        z = welch_z(curve_rhos, control_rhos)
        zs[str(p)] = z
        results[str(p)] = {
            "p": p, "b": b, "r": r,
            "p_prime": p_prime, "r_prime": r_prime,
            "point_count": cnt, "count_matches": cnt_ok,
            "P": list(P), "P_on_curve": p_on, "P_order_r": p_order,
            "P_minimal": minimal_ok,
            "target_orbit_failures": n_fail,
            "curve_mean_rho": sum(curve_rhos) / len(curve_rhos),
            "control_mean_rho": sum(control_rhos) / len(control_rhos),
            "curve_std_rho": (sum((x - sum(curve_rhos) / len(curve_rhos)) ** 2 for x in curve_rhos) / (len(curve_rhos) - 1)) ** 0.5,
            "control_std_rho": (sum((x - sum(control_rhos) / len(control_rhos)) ** 2 for x in control_rhos) / (len(control_rhos) - 1)) ** 0.5,
            "welch_z": z,
            "violations": len(violations),
            "n_curve": len(curve_rhos),
            "n_control": len(control_rhos),
        }

    Z_pool = sum(zs.values()) / math.sqrt(len(CURVES))
    max_abs_z = max(abs(z) for z in zs.values())
    supported = all_curves_ok and total_violations == 0 and max_abs_z <= 3.0 and abs(Z_pool) <= 2.5
    verdict = "supports" if supported else "refutes"
    out = {
        "ok": True,
        "outcome": verdict,
        "curves_certified": all_curves_ok,
        "total_violations": total_violations,
        "exact_fallback_count": fallbacks,
        "max_abs_z": max_abs_z,
        "Z_pool": Z_pool,
        "z_by_p": zs,
        "supported": supported,
        "per_curve": results,
    }
    print(json.dumps(out, sort_keys=True))
    # human-readable summary to stderr
    import sys
    print("SUMMARY", json.dumps({"outcome": verdict, "curves_certified": all_curves_ok,
                                  "total_violations": total_violations,
                                  "max_abs_z": max_abs_z, "Z_pool": Z_pool}), file=sys.stderr)
    for p in sorted(zs, key=int):
        print("p=%s z=%.6f curve_mean=%.6f control_mean=%.6f" % (
            p, zs[p], results[p]["curve_mean_rho"], results[p]["control_mean_rho"]), file=sys.stderr)


if __name__ == "__main__":
    main()
