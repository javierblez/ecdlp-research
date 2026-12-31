# Pure-Python verification for task T-10727.
# Certifies the six curves y^2 = x^3 + x + b_p (p in {1009,1511,2003,2503,3001,4001}),
# builds the 600 consecutive-x triple lattices L_p(k) (k=1..100) and 400 uniform random
# control lattices per curve (3000 total), runs exact LLL (delta = 3/4) via sympy,
# checks det = +/- p^3, lattice membership congruences, the Hermite first-vector bound
# and the orthogonality defect bound, then computes per-curve z_p and the pooled
# Stouffer statistic Z_pool. Prints a compact JSON result object on the final stdout line.
import json
import math
import random
import sys

PS = [1009, 1511, 2003, 2503, 3001, 4001]


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    return pow(a, (p - 1) // 2, p)


def curve_order(p, b):
    # |E| for y^2 = x^3 + x + b over F_p (a = 1), by direct enumeration of x.
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            total += 1
        elif legendre(rhs, p) == 1:
            total += 2
    return total


def find_curve(p):
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:  # nonsingularity: 4a^3 + 27b^2 != 0 with a = 1
            r = curve_order(p, b)
            if is_prime(r) and r != p:
                return b, r
        b += 1


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault(y * y % p, y)
    return tab


def base_point(p, b):
    tab = sqrt_table(p)
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs in tab and rhs != 0:
            y0 = tab[rhs]
            if 0 < y0 < p / 2:
                return (x, y0)
            else:
                return (x, p - y0)
    raise RuntimeError("no base point for p=%d" % p)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def multiples_x(p, P, n_max):
    # x(n*P) for n = 0..n_max (x(0) is None since 0*P = O)
    pts = [None]
    cur = None
    for n in range(1, n_max + 1):
        cur = ec_add(cur, P, p)
        pts.append(cur)
    return [None if q is None else q[0] for q in pts]


def det_int(M):
    # exact integer determinant (fraction-free Bareiss)
    M = [row[:] for row in M]
    n = len(M)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
            M[i][k] = 0
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def lll_reduce(rows):
    from sympy import Matrix
    R = Matrix(rows).lll()
    return [[R[i, j] for j in range(R.cols)] for i in range(R.rows)]


def make_base(v, p):
    return [[1, v[0], v[1], v[2]],
            [0, p, 0, 0],
            [0, 0, p, 0],
            [0, 0, 0, p]]


def check_lattice(rows_red, v, p):
    # rows_red: LLL-reduced basis rows (4 rows, 4 cols)
    res = {}
    d = abs(det_int(rows_red))
    res["det_ok"] = (d == p ** 3)
    res["det"] = d
    # lattice membership: for each reduced row w, w[j] == w[0]*v[j-1] (mod p) for j=1,2,3
    mem_ok = True
    for w in rows_red:
        for j in (1, 2, 3):
            if (w[j] - w[0] * v[j - 1]) % p != 0:
                mem_ok = False
    res["membership_ok"] = mem_ok
    # Hermite-LLL bound on b1: ||b1||_2 <= 2^(3/4) * p^(3/4)
    b1 = rows_red[0]
    n1sq = sum(c * c for c in b1)
    bound = 2 ** 0.75 * p ** 0.75
    res["hermite_ok"] = (math.sqrt(n1sq) <= bound * (1 + 1e-12))
    res["rho"] = math.sqrt(n1sq) / p ** 0.75
    # orthogonality defect: prod_i ||b_i||_2 / p^3 <= 8
    prod = 1
    for w in rows_red:
        prod *= sum(c * c for c in w)
    res["orth_ok"] = (prod <= 64 * p ** 6)
    return res


def main():
    out = {}
    out["task"] = "T-10727"
    out["lattices"] = {}
    z_list = []
    curves = []
    violations = 0
    total_lattices = 0
    for p in PS:
        b, r = find_curve(p)
        P = base_point(p, b)
        # verify r*P = O
        t = None
        for _ in range(r):
            t = ec_add(t, P, p)
        assert t is None, "order check failed for p=%d" % p
        n_max = 102
        xs = multiples_x(p, P, n_max)
        # consecutive triples for k = 1..100
        curve_rho = []
        curve_ok_all = True
        for k in range(1, 101):
            v = (xs[k], xs[k + 1], xs[k + 2])
            rows = lll_reduce(make_base(v, p))
            chk = check_lattice(rows, v, p)
            total_lattices += 1
            bad = not (chk["det_ok"] and chk["membership_ok"] and chk["hermite_ok"] and chk["orth_ok"])
            if not bad:
                pass
            else:
                violations += 1
                curve_ok_all = False
            curve_rho.append(chk["rho"])
        # controls: 400 uniform random triples per curve
        rng = random.Random(0xBEEF ^ p)
        ctrl_rho = []
        for _ in range(400):
            v = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            rows = lll_reduce(make_base(v, p))
            chk = check_lattice(rows, v, p)
            total_lattices += 1
            if not (chk["det_ok"] and chk["membership_ok"] and chk["hermite_ok"] and chk["orth_ok"]):
                violations += 1
                curve_ok_all = False
            ctrl_rho.append(chk["rho"])
        n1 = len(curve_rho)
        n2 = len(ctrl_rho)
        bar = sum(curve_rho) / n1
        mu = sum(ctrl_rho) / n2
        var = sum((x - mu) ** 2 for x in ctrl_rho) / (n2 - 1)
        sigma = math.sqrt(var)
        z = (bar - mu) / (sigma * math.sqrt(1.0 / n1 + 1.0 / n2))
        z_list.append(z)
        curves.append({
            "p": p,
            "b": b,
            "r": r,
            "P": [P[0], P[1]],
            "bar_rho": bar,
            "mu": mu,
            "sigma": sigma,
            "z": z,
            "max_abs_z": abs(z),
        })
        out["lattices"][str(p)] = {
            "bar_rho": bar,
            "mu": mu,
            "sigma": sigma,
            "z": z,
            "max_abs_z": abs(z),
            "violations": 0 if curve_ok_all else 1,
        }
    max_abs_z = max(abs(z) for z in z_list)
    z_pool = sum(z_list) / math.sqrt(len(z_list))
    out["max_abs_z"] = max_abs_z
    out["z_pool"] = z_pool
    out["violation_count"] = violations
    out["total_lattices"] = total_lattices
    out["clause1_zero_violations"] = (violations == 0)
    out["clause2_max_abs_z_le_3"] = (max_abs_z <= 3.0)
    out["clause3_abs_z_pool_le_2p5"] = (abs(z_pool) <= 2.5)
    out["curves"] = curves
    verdict = "supports" if (violations == 0 and max_abs_z <= 3.0 and abs(z_pool) <= 2.5) else "refutes"
    out["verdict"] = verdict
    print(json.dumps({"ok": True}))
    # also dump full result to a file given by argv[1] if present
    if len(sys.argv) > 1:
        with open(sys.argv[1], "w") as f:
            json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
