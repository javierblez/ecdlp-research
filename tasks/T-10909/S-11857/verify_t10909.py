#!/usr/bin/env python3
"""Exact-rational delta=3/4 LLL pseudorandomness test for consecutive
x([4j+1..4j+4]P) 4-tuples on six certified prime-order elliptic curves.
Pure Python stdlib; prints one compact JSON object on the final stdout line.
"""
import hashlib
import json
import math
from fractions import Fraction

from sympy import Matrix, Rational

PRIMES = [10007, 12007, 15013, 18013, 20011, 25013]
N_WIN = 30
K_CTRL = 30
DELTA = Fraction(3, 4)


def is_prime_trial(n):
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
    ls = pow(a, (p - 1) // 2, p)
    return 1 if ls == 1 else -1


def tonelli_shanks(n, p):
    """Tonelli-Shanks square root mod odd prime p; returns one root."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i == m:
                raise ValueError("Tonelli-Shanks failed")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def curve_order(p, a, b):
    # #E(F_p) = p + 1 + sum_x legendre(x^3 + a x + b, p)
    total = p + 1
    for x in range(p):
        total += legendre((x * x * x + a * x + b) % p, p)
    return total


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def certify_curve(p):
    a = 1
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = curve_order(p, a, b)
            hasse = (r - (p + 1)) ** 2 <= 4 * p
            if hasse and is_prime_trial(r):
                break
        b += 1
    # deterministically choose smallest x0 >= 1 giving a point, smaller y-root
    x0 = 1
    while True:
        f = (x0 * x0 * x0 + a * x0 + b) % p
        if f != 0 and legendre(f, p) == 1:
            y = tonelli_shanks(f, p)
            y0 = min(y % p, (-y) % p)
            if 0 < y0 <= (p - 1) // 2:
                P = (x0, y0)
                break
        x0 += 1
    assert ec_mul(r, P, p, a) is None, "order check failed"
    # smallest y positive root convention: verify
    return {"p": p, "a": a, "b": b, "r": r, "hasse": bool(hasse),
            "P": [x0, y0]}


def gso(B):
    n = len(B)
    m = len(B[0])
    bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    norms = []
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            dot = sum(Fraction(B[i][t]) * bstar[j][t] for t in range(m))
            muij = dot / norms[j]
            mu[i][j] = muij
            if muij != 0:
                v = [v[t] - muij * bstar[j][t] for t in range(m)]
        bstar.append(v)
        norms.append(sum(v[t] * v[t] for t in range(m)))
    return mu, norms, bstar


def lll_exact(B, delta=DELTA):
    """Exact-rational LLL (SymPy DomainMatrix over QQ) on row basis B.
    Returns (R, U) with R = U*B, U unimodular."""
    M = Matrix(B)
    Rm, Um = M.lll_transform(delta=Rational(delta.numerator, delta.denominator))
    n = len(B)
    m = len(B[0])
    R = [[int(Rm[i, j]) for j in range(m)] for i in range(n)]
    U = [[int(Um[i, j]) for j in range(n)] for i in range(n)]
    return R, U


def det_int(M):
    """Exact Bareiss determinant for integer square matrix."""
    n = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
        prev = piv
        for i in range(k + 1, n):
            A[i][k] = 0
    return sign * A[n - 1][n - 1]


def norm2(v):
    return sum(int(x) * int(x) for x in v)


def make_lattice(u, p):
    # rows: diag(p,p,p,p,1) with fifth row replaced by (u1,u2,u3,u4,1)
    return [[p, 0, 0, 0, 0],
            [0, p, 0, 0, 0],
            [0, 0, p, 0, 0],
            [0, 0, 0, p, 0],
            [u[0], u[1], u[2], u[3], 1]]


def test_one(u, p):
    B = make_lattice(u, p)
    R, U = lll_exact(B)
    detR = det_int(R)
    detU = det_int(U)
    # verify R = U*B exactly
    ub_ok = True
    for i in range(5):
        for j in range(5):
            val = sum(U[i][t] * B[t][j] for t in range(5))
            if val != R[i][j]:
                ub_ok = False
    det_ok = (abs(detR) == p ** 4) and (abs(detU) == 1) and ub_ok
    # modular congruence v_{i,m} == v_{i,5} * u_m (mod p)
    cong_viol = 0
    for i in range(5):
        q = R[i][4]
        for m in range(4):
            if (R[i][m] - q * u[m]) % p != 0:
                cong_viol += 1
    mu, norms, _ = gso(R)
    size_viol = 0
    for i in range(5):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                size_viol += 1
    lovasz_viol = 0
    for i in range(1, 5):
        rhs = (DELTA - mu[i][i - 1] * mu[i][i - 1]) * norms[i - 1]
        if norms[i] < rhs:
            lovasz_viol += 1
    b1n2 = norm2(R[0])
    rho = math.sqrt(b1n2) / (p ** 0.8)
    prod_norm = 1.0
    # log-domain accumulation for numerical stability
    log_sum = 0.0
    for i in range(5):
        n2 = norm2(R[i])
        log_sum += 0.5 * math.log(n2)
    eta = log_sum - 4.0 * math.log(p)
    return {"rho": rho, "eta": eta, "viol": cong_viol + size_viol + lovasz_viol,
            "inv_ok": bool(det_ok and cong_viol == 0 and size_viol == 0 and lovasz_viol == 0),
            "det_ok": det_ok, "cong_viol": cong_viol,
            "size_viol": size_viol, "lovasz_viol": lovasz_viol}


def sha_tuple(p, k, j):
    u = []
    for i in range(1, 5):
        s = f"D06-SDA-{p}-{k}-{j}-{i}".encode("ascii")
        h = hashlib.sha256(s).hexdigest()
        u.append(int(h, 16) % p)
    return u


def sample_std(xs):
    n = len(xs)
    mean = sum(xs) / n
    var = sum((x - mean) ** 2 for x in xs) / (n - 1)
    return mean, math.sqrt(var)


def main():
    curves = []
    for p in PRIMES:
        curves.append(certify_curve(p))

    total_lattices = 0
    total_inv_viol = 0
    det_viol = 0
    cong_viol = 0
    size_viol = 0
    lovasz_viol = 0
    per_curve = []
    z_rho_list = []
    z_eta_list = []

    for c in curves:
        p = c["p"]
        a = c["a"]
        b = c["b"]
        r = c["r"]
        P = tuple(c["P"])
        # compute x([k]P) for k=1..120 by iterative addition
        xs = []
        Q = None
        for k in range(1, 4 * N_WIN + 1):
            Q = ec_add(Q, P, p, a)
            xs.append(Q[0])
        # curve windows j=0..29: tuple (x([4j+1]P),...,x([4j+4]P))
        curve_rhos = []
        curve_etas = []
        for j in range(N_WIN):
            u = [xs[4 * j + 0], xs[4 * j + 1], xs[4 * j + 2], xs[4 * j + 3]]
            res = test_one(u, p)
            total_lattices += 1
            if not res["inv_ok"]:
                total_inv_viol += 1
            if not res["det_ok"]:
                det_viol += 1
            cong_viol += res["cong_viol"]
            size_viol += res["size_viol"]
            lovasz_viol += res["lovasz_viol"]
            curve_rhos.append(res["rho"])
            curve_etas.append(res["eta"])
        curve_mean_rho = sum(curve_rhos) / N_WIN
        curve_mean_eta = sum(curve_etas) / N_WIN

        # controls: K=30 batches, each N=30 windows (900 controls per curve)
        all_ctrl_rho = []
        all_ctrl_eta = []
        batch_rho_means = []
        batch_eta_means = []
        for k in range(K_CTRL):
            br = []
            be = []
            for j in range(N_WIN):
                u = sha_tuple(p, k, j)
                res = test_one(u, p)
                total_lattices += 1
                if not res["inv_ok"]:
                    total_inv_viol += 1
                if not res["det_ok"]:
                    det_viol += 1
                cong_viol += res["cong_viol"]
                size_viol += res["size_viol"]
                lovasz_viol += res["lovasz_viol"]
                br.append(res["rho"])
                be.append(res["eta"])
            all_ctrl_rho.extend(br)
            all_ctrl_eta.extend(be)
            batch_rho_means.append(sum(br) / N_WIN)
            batch_eta_means.append(sum(be) / N_WIN)

        # primary control statistics over all K*N = 900 uniform control windows
        ctrl_rho_mean, ctrl_rho_sd = sample_std(all_ctrl_rho)
        ctrl_eta_mean, ctrl_eta_sd = sample_std(all_ctrl_eta)
        z_rho = (curve_mean_rho - ctrl_rho_mean) / ctrl_rho_sd
        z_eta = (curve_mean_eta - ctrl_eta_mean) / ctrl_eta_sd
        # secondary: control statistics over the K=30 batch means
        bctrl_rho_mean, bctrl_rho_sd = sample_std(batch_rho_means)
        bctrl_eta_mean, bctrl_eta_sd = sample_std(batch_eta_means)
        batch_z_rho = (curve_mean_rho - bctrl_rho_mean) / bctrl_rho_sd
        batch_z_eta = (curve_mean_eta - bctrl_eta_mean) / bctrl_eta_sd
        z_rho_list.append(z_rho)
        z_eta_list.append(z_eta)
        per_curve.append({
            "p": p, "b": b, "r": r, "P": list(P),
            "curve_mean_rho": curve_mean_rho,
            "curve_mean_eta": curve_mean_eta,
            "ctrl_mean_rho": ctrl_rho_mean,
            "ctrl_sd_rho": ctrl_rho_sd,
            "ctrl_mean_eta": ctrl_eta_mean,
            "ctrl_sd_eta": ctrl_eta_sd,
            "z_rho": z_rho,
            "z_eta": z_eta,
            "batch_ctrl_sd_rho": bctrl_rho_sd,
            "batch_ctrl_sd_eta": bctrl_eta_sd,
            "batch_z_rho": batch_z_rho,
            "batch_z_eta": batch_z_eta,
            "n_curve": N_WIN, "k_ctrl": K_CTRL,
            "n_ctrl": K_CTRL * N_WIN,
        })

    Zpool_rho = sum(z_rho_list) / math.sqrt(6)
    Zpool_eta = sum(z_eta_list) / math.sqrt(6)
    max_abs_z_rho = max(abs(z) for z in z_rho_list)
    max_abs_z_eta = max(abs(z) for z in z_eta_list)

    clause1 = (total_lattices == 5580 and total_inv_viol == 0 and
               det_viol == 0 and cong_viol == 0 and size_viol == 0 and lovasz_viol == 0)
    clause2 = (max_abs_z_rho <= 3.0 and max_abs_z_eta <= 3.0)
    clause3 = (abs(Zpool_rho) <= 2.5 and abs(Zpool_eta) <= 2.5)
    supported = clause1 and clause2 and clause3
    result = {
        "ok": True,
        "hypothesis_supported": supported,
        "clause1_invariants": clause1,
        "clause2_per_curve_z": clause2,
        "clause3_pooled_z": clause3,
        "total_lattices": total_lattices,
        "invariant_violations": total_inv_viol,
        "det_violations": det_viol,
        "congruence_violations": cong_viol,
        "size_violations": size_viol,
        "lovasz_violations": lovasz_viol,
        "max_abs_z_rho": max_abs_z_rho,
        "max_abs_z_eta": max_abs_z_eta,
        "Zpool_rho": Zpool_rho,
        "Zpool_eta": Zpool_eta,
        "curves": per_curve,
    }
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
