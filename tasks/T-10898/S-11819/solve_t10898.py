#!/usr/bin/env python3
"""
T-10898: LLL shortest-vector pseudorandomness of consecutive secant-slope lattices
on four prime-order curves E_i/F_{p_i}, dimensions m in {4,6}.

Pure standard library (no external packages). Exact integer LLL (de Weger style,
delta = 3/4), Welch two-sample t statistic, exact two-sample Kolmogorov-Smirnov
p-value via lattice-path dynamic programming. Deterministic seed = 10898.
"""
import json
import math
import random
import time

SEED = 10898
N = 200
CURVES = [
    # (name, p, a, b, r, Px, Py)
    ("E1", 1000000007, 7, 19, 1000004059, 1, 246187137),
    ("E2", 2000000011, 1, 5, 1999942177, 7, 1155927744),
    ("E3", 3000000019, 3, 3, 3000017341, 6, 2644957143),
    ("E4", 4000000007, 3, 5, 3999937427, 1, 3),
]
MS = [4, 6]


# ---------- Elliptic-curve arithmetic over F_p (affine) ----------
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
        # doubling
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


def is_probable_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # deterministic witnesses for n < 3.3e24: first 13 primes suffice for < 2^64
    for a0 in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        x = pow(a0, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


# ---------- Exact integer LLL, delta = 3/4 ----------
def lll_int(B0, delta_num=3, delta_den=4):
    """Exact integer LLL (de Weger integral Gram-Schmidt representation)."""
    B = [list(v) for v in B0]
    n = len(B)
    dim = len(B[0])
    d = [0] * (n + 1)
    d[0] = 1
    u = [[0] * n for _ in range(n)]
    for i in range(n):
        bi = B[i]
        for j in range(i + 1):
            bj = B[j]
            val = sum(bi[t] * bj[t] for t in range(dim))
            for kk in range(j):
                val = (d[kk + 1] * val - u[i][kk] * u[j][kk]) // d[kk]
            u[i][j] = val
        d[i + 1] = u[i][i]
    k = 1
    while k < n:
        # size-reduce b_k against b_{k-1}, ..., b_0
        for j in range(k - 1, -1, -1):
            uu = u[k][j]
            dd = d[j + 1]
            if 2 * abs(uu) > dd:
                q = (2 * uu + dd) // (2 * dd)  # nearest integer (ties toward +inf)
                if q:
                    bk = B[k]
                    bj = B[j]
                    for t in range(dim):
                        bk[t] -= q * bj[t]
                    for l in range(j):
                        u[k][l] -= q * u[j][l]
                    u[k][j] = uu - q * dd
        # Lovasz condition: delta_den*d[k+1]*d[k-1] >= delta_num*d[k]^2 - delta_den*u^2
        lhs = delta_den * d[k + 1] * d[k - 1]
        rhs = delta_num * d[k] * d[k] - delta_den * u[k][k - 1] * u[k][k - 1]
        if lhs >= rhs:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            old_dk = d[k]
            old_dk1 = d[k + 1]
            old_dkm1 = d[k - 1]
            uv = u[k][k - 1]
            new_dk = (old_dkm1 * old_dk1 + uv * uv) // old_dk
            rowk = u[k][: k - 1]
            rowprev = u[k - 1][: k - 1]
            for i in range(k + 1, n):
                old_ikm1 = u[i][k - 1]
                old_ik = u[i][k]
                new_ik = (old_dk1 * old_ikm1 - uv * old_ik) // old_dk
                new_ikm1 = (new_dk * old_ik + uv * new_ik) // old_dk1
                u[i][k] = new_ik
                u[i][k - 1] = new_ikm1
            for j in range(k - 1):
                u[k - 1][j] = rowk[j]
                u[k][j] = rowprev[j]
            u[k][k - 1] = uv
            u[k - 1][k - 1] = new_dk
            d[k] = new_dk
            k = max(k - 1, 1)
    return B


def lattice_basis(vals, p):
    """Rows: row0=(p,0..0), row k=(-vals[k-1], 0..1..0) with 1 in column k."""
    m = len(vals)
    B = [[p] + [0] * m]
    for k in range(1, m + 1):
        row = [-vals[k - 1]] + [0] * m
        row[k] = 1
        B.append(row)
    return B


def shortest_norm_sq(vals, p):
    B = lattice_basis(vals, p)
    R = lll_int(B)
    return sum(x * x for x in R[0])


# ---------- Statistics ----------
def mean(xs):
    return sum(xs) / len(xs)


def sample_var(xs):
    mu = mean(xs)
    return sum((x - mu) ** 2 for x in xs) / (len(xs) - 1)


def welch_t(xs, ys):
    nx = len(xs)
    ny = len(ys)
    mx = mean(xs)
    my = mean(ys)
    vx = sample_var(xs)
    vy = sample_var(ys)
    se2 = vx / nx + vy / ny
    if se2 == 0:
        return 0.0, 0.0, mx, my
    t = (mx - my) / math.sqrt(se2)
    df = se2 * se2 / ((vx / nx) ** 2 / (nx - 1) + (vy / ny) ** 2 / (ny - 1))
    return t, df, mx, my


def ks_stat_and_exact_p(xs, ys):
    """Two-sample KS statistic and exact p-value under the continuous null.
    xs, ys are integer squared norms; ties are grouped for the observed statistic.
    D_obs = K/(nx*ny), and p = P(D_{nx,ny} >= D_obs) via lattice-path DP.
    """
    nx = len(xs)
    ny = len(ys)
    combined = [(v, 0) for v in xs] + [(v, 1) for v in ys]
    combined.sort(key=lambda t: t[0])
    i = 0
    j = 0
    K = 0
    pos = 0
    total = nx + ny
    while pos < total:
        v = combined[pos][0]
        while pos < total and combined[pos][0] == v:
            if combined[pos][1] == 0:
                i += 1
            else:
                j += 1
            pos += 1
        diff = abs(i * ny - j * nx)
        if diff > K:
            K = diff
    D = K / (nx * ny)
    if K == 0:
        return 0.0, 1.0
    # Count paths from (0,0) to (nx,ny) staying strictly inside |i*ny - j*nx| < K.
    dp = [[0] * (ny + 1) for _ in range(nx + 1)]
    for a in range(nx + 1):
        for b in range(ny + 1):
            if abs(a * ny - b * nx) < K:
                if a == 0 and b == 0:
                    dp[a][b] = 1
                else:
                    val = 0
                    if a > 0:
                        val += dp[a - 1][b]
                    if b > 0:
                        val += dp[a][b - 1]
                    dp[a][b] = val
    good = dp[nx][ny]
    total_paths = math.comb(nx + ny, nx)
    p = (total_paths - good) / total_paths
    return D, p


def main():
    t_start = time.time()
    rng = random.Random(SEED)

    # ---- Certificate checks for the four curves ----
    curve_certs = []
    for name, p, a, b, r, Px, Py in CURVES:
        disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        assert disc != 0, name + " singular"
        on_curve = (Py * Py - (pow(Px, 3, p) + a * Px + b)) % p == 0
        assert on_curve, name + " P not on curve"
        r_prime = is_probable_prime(r)
        assert r_prime and r != p, name + " order issue"
        P = (Px, Py)
        assert ec_mul(r, P, p, a) is None, name + " [r]P != O"
        assert ec_mul(r - 1, P, p, a) == (Px, (-Py) % p), name + " [r-1]P != -P"
        # Hasse bound + r | #E and 2r > #E_max forces #E = r
        hasse_ok = abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
        assert hasse_ok and 2 * r > p + 1 + 2 * math.sqrt(p), name + " order not prime-order"
        curve_certs.append({
            "curve": name, "p": p, "a": a, "b": b, "r": r,
            "r_prime": r_prime, "P_on_curve": on_curve,
            "rP_is_O": True, "hasse_prime_order": True,
        })

    comparisons = []
    telescope_checked = 0
    telescope_ok = 0
    total_lattices = 0

    for name, p, a, b, r, Px, Py in CURVES:
        P = (Px, Py)
        p_root = {}
        for m in MS:
            p_root[m] = p ** (1.0 / (m + 1))
            linear_curve = []
            squared_curve = []
            ctrl = []
            for trial in range(N):
                # sample scalar n with 1 < n < r - m - 2
                n = rng.randrange(2, r - m - 2)
                Q = ec_mul(n, P, p, a)
                assert Q is not None
                slopes = []
                Qk = Q
                xs_Q = [Q[0]]
                # Q_k = Q + [k]P, k=1..m+1
                Qpts = [Q]
                for k in range(1, m + 2):
                    Qk = ec_add(Qk, P, p, a)
                    assert Qk is not None
                    Qpts.append(Qk)
                for k in range(1, m + 1):
                    xk, yk = Qpts[k]
                    denom = (xk - Px) % p
                    assert denom != 0
                    lam = ((yk - Py) * pow(denom, p - 2, p)) % p
                    slopes.append(lam)
                    # telescoping identity lambda_k^2 = x(Q+[k+1]P)+x(Q+[k]P)+x(P)
                    lhs = (lam * lam) % p
                    rhs = (Qpts[k + 1][0] + Qpts[k][0] + Px) % p
                    telescope_checked += 1
                    if lhs == rhs:
                        telescope_ok += 1
                sq = [(v * v) % p for v in slopes]
                linear_curve.append(shortest_norm_sq(slopes, p))
                squared_curve.append(shortest_norm_sq(sq, p))
                total_lattices += 2
            # matched uniform random control tuples in F_p^m
            for trial in range(N):
                rv = [rng.randrange(p) for _ in range(m)]
                ctrl.append(shortest_norm_sq(rv, p))
                total_lattices += 1

            assert telescope_checked == telescope_ok
            for family, cs in (
                ("linear", linear_curve),
                ("squared", squared_curve),
            ):
                ct = ctrl
                rc = [math.sqrt(s) / p_root[m] for s in cs]
                rt = [math.sqrt(s) / p_root[m] for s in ct]
                tstat, df, mc, mt = welch_t(rc, rt)
                D, pval = ks_stat_and_exact_p(cs, ct)
                comparisons.append({
                    "curve": name, "p": p, "m": m, "family": family,
                    "n_curve": N, "n_control": N,
                    "curve_mean_rho": mc,
                    "curve_sd_rho": math.sqrt(sample_var(rc)),
                    "curve_min_rho": min(rc),
                    "ctrl_mean_rho": mt,
                    "ctrl_sd_rho": math.sqrt(sample_var(rt)),
                    "ctrl_min_rho": min(rt),
                    "welch_t": tstat,
                    "welch_df": df,
                    "ks_stat": D,
                    "ks_p_value": pval,
                    "passes_t": abs(tstat) < 3.0,
                    "passes_ks": pval > 0.005,
                })

    all_t = all(c["passes_t"] for c in comparisons)
    all_ks = all(c["passes_ks"] for c in comparisons)
    supported = bool(all_t and all_ks)
    max_abs_t = max(abs(c["welch_t"]) for c in comparisons)
    min_ks_p = min(c["ks_p_value"] for c in comparisons)
    max_ks_stat = max(c["ks_stat"] for c in comparisons)
    elapsed = time.time() - t_start

    results = {
        "ok": True,
        "task": "T-10898",
        "seed": SEED,
        "N": N,
        "elapsed_s": round(elapsed, 3),
        "curve_certificates": curve_certs,
        "telescope_checked": telescope_checked,
        "telescope_ok": telescope_ok,
        "total_lattices": total_lattices,
        "comparisons": comparisons,
        "max_abs_welch_t": max_abs_t,
        "min_ks_p_value": min_ks_p,
        "max_ks_stat": max_ks_stat,
        "all_t_below_3": all_t,
        "all_ks_p_above_0.005": all_ks,
        "hypothesis_supported": supported,
    }
    print(json.dumps(results, separators=(",", ":")))


if __name__ == "__main__":
    main()
