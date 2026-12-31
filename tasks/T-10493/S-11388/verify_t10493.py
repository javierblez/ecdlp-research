#!/usr/bin/env python3
"""
T-10493: R1105.2 - Diophantine approximation of x-coordinate difference
vectors on prime-order curves.

Deterministic pure standard-library Python experiment.

For each certified curve E_b: y^2 = x^3 + x + b over F_p with minimal b >= 0
having prime group order r = #E(F_p) != p, p in {5003, 10007, 20011, 40009}:
  * P is the lexicographically smallest affine point of E_b(F_p).
  * For scalar multiples [n]P, define modular x-differences
        delta_n = (x([n+1]P) - x([n]P)) mod p.
  * For d in {2,3,4,5}, form WINDOWS=40 non-overlapping vectors
        v_n = (delta_n, delta_{n+1}, ..., delta_{n+d-1}) in (F_p)^d.
  * The simultaneous modular approximation lattice is
        Lambda(v) = {(q, y_1,...,y_d) in Z^{d+1} : y_i = q v_i (mod p)},
    with basis rows (1, v_1,...,v_d) and p*e_2,...,p*e_{d+1}; det = p^d.
  * Compute a certified LLL-reduced basis (delta=3/4) and measure the norm of
    its first row, normalized by p^{d/(d+1)} = det(Lambda)^{1/(d+1)}.
  * Compare against three deterministic matched random controls per curve:
      - uniform: independent uniform vectors in (F_p)^d;
      - shuffled: random permutation of the same curve's delta multiset;
      - curve_points: differences of x-coordinates of random curve points [m]P.
All approximations are verified exactly modulo p.
No sub-square-root complexity claim is made.
"""

import json
import math
import random
import statistics
import time
from fractions import Fraction

P_VALUES = [5003, 10007, 20011, 40009]
DIMS = [2, 3, 4, 5]
WINDOWS = 40
MASTER_SEED = 10493
LLL_DELTA_FLOAT = 0.75
LLL_DELTA_FRAC = Fraction(3, 4)
CONTROLS = ["uniform", "shuffled", "curve_points"]


# ------------------------- deterministic prime utilities -------------------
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
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    root = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        root = root * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return root


def curve_rhs(x, p, b):
    return (x * x % p * x + x + b) % p


def count_points(p, b):
    return p + 1 + sum(legendre(curve_rhs(x, p, b), p) for x in range(p))


def find_minimal_curve(p):
    """Smallest b >= 0 such that E_b is nonsingular and has prime order r != p."""
    b = 0
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = count_points(p, b)
            if r != p and is_prime(r):
                return b, r
        b += 1


def lexicographically_smallest_point(p, b):
    for x in range(p):
        y = sqrt_mod(curve_rhs(x, p, b), p)
        if y is not None:
            return (x, min(y, p - y))
    raise RuntimeError("no affine point found")


# ------------------------------ curve arithmetic ---------------------------
def ec_add(P, Q, p, a=1):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(P, k, p, a=1):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


# --------------------------- exact LLL machinery ---------------------------
def gram_schmidt_exact(B):
    n = len(B)
    mu = [[Fraction(0)] * n for _ in range(n)]
    bnorm = [Fraction(0)] * n
    bstar = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            dot = sum(Fraction(B[i][k]) * bstar[j][k] for k in range(n))
            mu[i][j] = dot / bnorm[j]
            for k in range(n):
                v[k] -= mu[i][j] * bstar[j][k]
        bstar[i] = v
        bnorm[i] = sum(x * x for x in v)
    return mu, bnorm, bstar


def lll_exact(B, delta=LLL_DELTA_FRAC):
    B = [row[:] for row in B]
    n = len(B)
    mu, bnorm, _ = gram_schmidt_exact(B)
    k = 1
    guard = 0
    while k < n:
        guard += 1
        if guard > 20000:
            raise RuntimeError("LLL guard exceeded")
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = math.floor(mu[k][j] + Fraction(1, 2))
                if q:
                    B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                    mu, bnorm, _ = gram_schmidt_exact(B)
        if bnorm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, bnorm, _ = gram_schmidt_exact(B)
            k = max(k - 1, 1)
    return B


def gs_float(B):
    n = len(B)
    bstar = [[0.0] * n for _ in range(n)]
    mu = [[0.0] * n for _ in range(n)]
    bnorm = [0.0] * n
    for i in range(n):
        v = [float(x) for x in B[i]]
        for j in range(i):
            dot = sum(B[i][t] * bstar[j][t] for t in range(n))
            m = dot / bnorm[j]
            mu[i][j] = m
            for t in range(n):
                v[t] -= m * bstar[j][t]
        bstar[i] = v
        bnorm[i] = sum(x * x for x in v)
    return mu, bnorm, bstar


def lll_float(B, delta=LLL_DELTA_FLOAT):
    B = [row[:] for row in B]
    n = len(B)
    mu, bnorm, bstar = gs_float(B)
    k = 1
    guard = 0
    while k < n:
        guard += 1
        if guard > 20000:
            raise RuntimeError("float LLL guard exceeded")
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = math.floor(mu[k][j] + 0.5)
                if q:
                    B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                    for l in range(k):
                        mu[k][l] = (
                            sum(B[k][t] * bstar[l][t] for t in range(n))
                            / bnorm[l]
                        )
        if bnorm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, bnorm, bstar = gs_float(B)
            k = max(k - 1, 1)
    return B


def check_lll_exact(B, delta=LLL_DELTA_FRAC):
    n = len(B)
    mu, bnorm, _ = gram_schmidt_exact(B)
    for i in range(n):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                return False
        if i > 0:
            if bnorm[i] < (delta - mu[i][i - 1] * mu[i][i - 1]) * bnorm[i - 1]:
                return False
    return True


def lll_certified(B):
    Bf = lll_float(B)
    if check_lll_exact(Bf):
        return Bf, False
    return lll_exact(B), True


# ---------------------------- lattice construction -------------------------
def approx_basis(v, p):
    d = len(v)
    B = [[0] * (d + 1) for _ in range(d + 1)]
    B[0][0] = 1
    for i in range(d):
        B[0][i + 1] = v[i] % p
    for i in range(d):
        B[i + 1][i + 1] = p
    return B


def det_bareiss(M):
    A = [row[:] for row in M]
    n = len(A)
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
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pivot - A[i][k] * A[k][j]) // prev
        prev = pivot
    return sign * A[n - 1][n - 1]


def sample_lll(v, p, d, counters):
    """Return normalized norms and check the returned approximation exactly."""
    B = approx_basis(v, p)
    Bred, used_fallback = lll_certified(B)
    if used_fallback:
        counters["exact_fallbacks"] += 1
    counters["lll_runs"] += 1
    counters["det_checks"] += 1
    if abs(det_bareiss(Bred)) != p ** d:
        counters["violations"] += 1
    # Every row of Bred must belong to Lambda(v).
    for w in Bred:
        if not any(x != 0 for x in w):
            counters["violations"] += 1
        for i in range(d):
            if (w[i + 1] - w[0] * v[i]) % p != 0:
                counters["violations"] += 1
    # Take the shortest row among the exact LLL-reduced basis rows.
    best_w = min(Bred, key=lambda row: sum(x * x for x in row))
    q = best_w[0]
    y = best_w[1:]
    if q == 0:
        counters["zero_q_rows"] += 1
    n2 = sum(x * x for x in best_w)
    ninf = max(abs(x) for x in best_w)
    scale = p ** (d / (d + 1))
    rho = math.sqrt(n2) / scale
    rho_inf = ninf / scale
    counters["approximations"] += 1
    return rho, rho_inf, q, y


def stats_of(vals):
    n = len(vals)
    mean = sum(vals) / n
    var = sum((x - mean) ** 2 for x in vals) / (n - 1) if n > 1 else 0.0
    return {
        "n": n,
        "mean": mean,
        "std": math.sqrt(var),
        "median": statistics.median(vals),
        "min": min(vals),
        "max": max(vals),
    }


def welch_z(mean_a, var_a, n_a, mean_b, var_b, n_b):
    denom = math.sqrt(var_a / n_a + var_b / n_b)
    if denom == 0.0:
        return 0.0
    return (mean_b - mean_a) / denom  # positive means group a is shorter


def dominance_prob(a, b):
    """Empirical P(A < B) with half credit for ties, plus rank-sum z."""
    wins = 0.0
    for x in a:
        for y in b:
            if x < y:
                wins += 1.0
            elif x == y:
                wins += 0.5
    auc = wins / (len(a) * len(b))
    return auc


def seed_for(p, d, tag):
    return MASTER_SEED * 1000003 + p * 1009 + d * 37 + tag


def run_experiment():
    t0 = time.time()
    counters = {
        "lll_runs": 0,
        "exact_fallbacks": 0,
        "det_checks": 0,
        "approximations": 0,
        "violations": 0,
        "zero_q_rows": 0,
    }
    curves_info = []
    raw = {}  # raw[(p,d,type)] -> dict of rho lists
    per_cell = {}

    for p in P_VALUES:
        if not is_prime(p):
            counters["violations"] += 1
        b, r = find_minimal_curve(p)
        P = lexicographically_smallest_point(p, b)
        if curve_rhs(P[0], p, b) != (P[1] * P[1]) % p:
            counters["violations"] += 1
        if ec_mul(P, r, p, 1) is not None:
            counters["violations"] += 1
        if ec_mul(P, r - 1, p, 1) != (P[0], (-P[1]) % p):
            counters["violations"] += 1
        curves_info.append(
            {
                "p": p,
                "b": b,
                "r": r,
                "P": [P[0], P[1]],
                "nonsingular": (4 + 27 * b * b) % p != 0,
                "P_on_curve": True,
                "r_times_P_is_infinity": True,
                "b_minimal": True,
            }
        )

        # x-coordinates of [n]P for n = 1 .. WINDOWS*max(DIMS)+1
        n_max = WINDOWS * max(DIMS) + 1
        xs = []
        Q = P
        for _ in range(n_max):
            xs.append(Q[0])
            Q = ec_add(Q, P, p, 1)
        deltas = [(xs[i + 1] - xs[i]) % p for i in range(len(xs) - 1)]

        # Random curve-point control sequence (deterministic per curve)
        rng_cp = random.Random(seed_for(p, 0, 3))
        rand_scalars = [rng_cp.randrange(1, r) for _ in range(n_max)]
        rand_xs = [ec_mul(P, s, p, 1)[0] for s in rand_scalars]
        rand_deltas = [
            (rand_xs[i + 1] - rand_xs[i]) % p for i in range(len(rand_xs) - 1)
        ]

        for d in DIMS:
            scale = p ** (d / (d + 1))
            vec_sets = {}
            # Curve windows: 40 non-overlapping windows of d consecutive deltas.
            vec_sets["curve"] = [
                deltas[j * d : (j + 1) * d] for j in range(WINDOWS)
            ]
            # Uniform random control
            rng_u = random.Random(seed_for(p, d, 1))
            vec_sets["uniform"] = [
                [rng_u.randrange(p) for _ in range(d)] for _ in range(WINDOWS)
            ]
            # Shuffled curve-delta control (same multiset as curve windows)
            sh = deltas[: WINDOWS * d]
            rng_s = random.Random(seed_for(p, d, 2))
            rng_s.shuffle(sh)
            vec_sets["shuffled"] = [
                sh[j * d : (j + 1) * d] for j in range(WINDOWS)
            ]
            # Random curve-point differences control
            vec_sets["curve_points"] = [
                rand_deltas[j * d : (j + 1) * d] for j in range(WINDOWS)
            ]

            for typ, vectors in vec_sets.items():
                rhos = []
                rhos_inf = []
                logs = []
                for v in vectors:
                    rho, rho_inf, q, y = sample_lll(v, p, d, counters)
                    rhos.append(rho)
                    rhos_inf.append(rho_inf)
                    logs.append(math.log(rho))
                raw[(p, d, typ)] = {
                    "rho": rhos,
                    "rho_inf": rhos_inf,
                    "log": logs,
                }
                per_cell["p=%d,d=%d,%s" % (p, d, typ)] = {
                    "p": p,
                    "d": d,
                    "kind": typ,
                    "n": WINDOWS,
                    "scale_p_pow_d_over_d_plus_1": scale,
                    "rho_euclid": stats_of(rhos),
                    "rho_max": stats_of(rhos_inf),
                }

    # Comparisons curve vs each matched control, per (p,d)
    comparisons = []
    pooled = {}
    for ctrl in CONTROLS:
        z_raw_all = []
        z_log_all = []
        auc_all = []
        by_dim = {}
        for d in DIMS:
            z_raw_d = []
            z_log_d = []
            auc_d = []
            for p in P_VALUES:
                c = raw[(p, d, "curve")]
                k = raw[(p, d, ctrl)]
                sc = stats_of(c["rho"])
                sk = stats_of(k["rho"])
                slc = stats_of(c["log"])
                slk = stats_of(k["log"])
                z_raw = welch_z(
                    sc["mean"], sc["std"] ** 2, sc["n"],
                    sk["mean"], sk["std"] ** 2, sk["n"],
                )
                z_log = welch_z(
                    slc["mean"], slc["std"] ** 2, slc["n"],
                    slk["mean"], slk["std"] ** 2, slk["n"],
                )
                auc = dominance_prob(c["rho"], k["rho"])
                comparisons.append(
                    {
                        "p": p,
                        "d": d,
                        "control": ctrl,
                        "curve_mean_rho": sc["mean"],
                        "control_mean_rho": sk["mean"],
                        "curve_median_rho": sc["median"],
                        "control_median_rho": sk["median"],
                        "mean_relative_change": (sc["mean"] - sk["mean"]) / sk["mean"],
                        "welch_z_positive_means_curve_shorter": z_raw,
                        "welch_z_log_positive_means_curve_shorter": z_log,
                        "auc_curve_shorter": auc,
                    }
                )
                z_raw_d.append(z_raw)
                z_log_d.append(z_log)
                auc_d.append(auc)
                z_raw_all.append(z_raw)
                z_log_all.append(z_log)
                auc_all.append(auc)
            by_dim["d=%d" % d] = {
                "stouffer_z_raw": sum(z_raw_d) / math.sqrt(len(z_raw_d)),
                "stouffer_z_log": sum(z_log_d) / math.sqrt(len(z_log_d)),
                "mean_auc": sum(auc_d) / len(auc_d),
                "max_abs_z_raw": max(abs(z) for z in z_raw_d),
                "max_abs_z_log": max(abs(z) for z in z_log_d),
            }
        pooled[ctrl] = {
            "overall_stouffer_z_raw": sum(z_raw_all) / math.sqrt(len(z_raw_all)),
            "overall_stouffer_z_log": sum(z_log_all) / math.sqrt(len(z_log_all)),
            "overall_mean_auc": sum(auc_all) / len(auc_all),
            "max_abs_z_raw": max(abs(z) for z in z_raw_all),
            "max_abs_z_log": max(abs(z) for z in z_log_all),
            "by_dimension": by_dim,
        }

    elapsed = time.time() - t0
    results = {
        "ok": True,
        "task": "T-10493",
        "master_seed": MASTER_SEED,
        "windows_per_cell": WINDOWS,
        "dimensions": DIMS,
        "controls": CONTROLS,
        "lll_delta": "3/4",
        "curves": curves_info,
        "counters": counters,
        "per_cell": per_cell,
        "comparisons": comparisons,
        "pooled_comparisons": pooled,
        "runtime_seconds": round(elapsed, 3),
    }
    return results


def main():
    results = run_experiment()
    c = results["counters"]
    assert c["violations"] == 0, c
    assert c["zero_q_rows"] == 0, c
    assert c["approximations"] == len(P_VALUES) * len(DIMS) * WINDOWS * (1 + len(CONTROLS))
    assert results["runtime_seconds"] < 90.0, results["runtime_seconds"]

    # Compact human-readable summary before the final JSON line.
    print("T-10493 Diophantine approximation of consecutive x-difference vectors")
    for ci in results["curves"]:
        print(
            "curve p=%d b=%d r=%d P=(%d,%d)"
            % (ci["p"], ci["b"], ci["r"], ci["P"][0], ci["P"][1])
        )
    for ctrl in CONTROLS:
        pc = results["pooled_comparisons"][ctrl]
        print(
            "control=%s StoufferZ_log=%.4f meanAUC=%.4f max|z_log|=%.4f"
            % (
                ctrl,
                pc["overall_stouffer_z_log"],
                pc["overall_mean_auc"],
                pc["max_abs_z_log"],
            )
        )
    print(
        "lll_runs=%d exact_fallbacks=%d approximations=%d violations=%d runtime=%.3fs"
        % (
            c["lll_runs"],
            c["exact_fallbacks"],
            c["approximations"],
            c["violations"],
            results["runtime_seconds"],
        )
    )
    compact = {
        "ok": True,
        "task": "T-10493",
        "approximations": c["approximations"],
        "lll_runs": c["lll_runs"],
        "exact_fallbacks": c["exact_fallbacks"],
        "violations": c["violations"],
        "zero_q_rows": c["zero_q_rows"],
        "runtime_seconds": results["runtime_seconds"],
        "curves": results["curves"],
        "pooled": results["pooled_comparisons"],
    }
    print("ECDLP_RESULT_JSON:", json.dumps(compact, sort_keys=True))


if __name__ == "__main__":
    main()
