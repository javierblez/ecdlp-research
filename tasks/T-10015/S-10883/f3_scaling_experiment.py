#!/usr/bin/env python3
"""
T-10015: exact f3 decomposition-rate scaling vs p and bound B.

Curve model: E/F_p : y^2 = x^3 + a*x + b, with #E(F_p) = r prime and r != p.
P is a non-infinity point, hence a generator of E(F_p) because r is prime.

Factor base for bound B:
    F_B = { R in <P> : 0 <= x(R) <= B }.
This set is negation-closed because x(-R) = x(R).

Pair set:
    PairX_B = { x(P1+P2) : P1,P2 in F_B, P1+P2 != O }.

A nonzero target Q in <P> has an f3 decomposition Q = P1+P2+P3 with Pi in F_B
iff either Q in F_B (use Q + R + (-R)) or some P3 in F_B satisfies
x(Q-P3) in PairX_B.  The second condition works because if Q-P3 = -(P1+P2),
then Q = P3 + (-P1) + (-P2), and -P1,-P2 are in F_B.

For each curve we sample N distinct nonzero targets Q=[n]P and report the
fraction that decompose, with a Wilson 95% interval.  The script also cross-checks
the PairX criterion against brute-force enumeration of all triples for the two
smallest bounds, and reconstructs one explicit decomposition for a sample of
decomposed targets at every bound.
"""

import json
import math
import random
import sys

SEED = 10015
N_TARGETS = 1500
# Extra bounds: cube root, two intermediate exponents, square root.
ALPHAS = (1.0 / 3.0, 0.38, 0.42, 0.50)
# Bounds used for the independent brute-force triple cross-check.
BRUTE_ALPHAS = (1.0 / 3.0, 0.38)
# A curve is admissible only if r = #E is prime, r != p, and r > 1000.
CURVES = [
    (1009, 421, 388, 1051),
    (1103, 61, 261, 1069),
    (1301, 859, 704, 1283),
    (1511, 723, 1474, 1559),
    (1801, 424, 1402, 1753),
    (2203, 420, 879, 2287),
    (3001, 234, 1761, 2927),
    (4001, 19, 3727, 3967),
    (5003, 35, 3441, 4919),
    (6007, 4353, 2451, 6011),
    (8009, 6448, 1610, 7951),
    (10007, 9095, 4781, 10111),
    (20011, 12733, 2008, 19843),
    (30011, 26529, 1830, 29989),
    (50021, 34622, 39672, 49853),
    (80021, 43142, 5745, 79579),
    (100003, 77758, 44898, 99709),
]


def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mod_sqrt(a, p):
    """Tonelli-Shanks square root modulo an odd prime p."""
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
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def count_points(p, a, b):
    """Exact #E(F_p) for p <= 1e5 by direct x-coordinate summation."""
    n = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n


def neg(P, p):
    # Negation on short Weierstrass y^2 = x^3 + a*x + b keeps x and flips y.
    return None if P is None else (P[0], (p - P[1]) % p)


def add(P, Q, p):
    """Affine addition on y^2 = x^3 + a*x + b; O is None."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A_GLOBAL) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = add(R, Q, p)
        Q = add(Q, Q, p)
        k >>= 1
    return R


A_GLOBAL = None


def set_a(a):
    global A_GLOBAL
    A_GLOBAL = a


def points_with_x_le(p, a, b, B):
    """All affine points with 0 <= x <= B (both signs, plus y=0 if any)."""
    pts = []
    for x in range(B + 1):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
            continue
        y = mod_sqrt(rhs, p)
        if y is not None:
            pts.append((x, y))
            pts.append((x, (p - y) % p))
    return pts


def wilson(k, n, z=1.959963984540054):
    if n == 0:
        return (0.0, 0.0)
    ph = k / n
    den = 1.0 + z * z / n
    center = (ph + z * z / (2 * n)) / den
    half = z * math.sqrt(ph * (1 - ph) / n + z * z / (4 * n * n)) / den
    return (max(0.0, center - half), min(1.0, center + half))


def ols_no_intercept(xs, ys):
    """Least-squares slope through the origin."""
    sx2 = sum(x * x for x in xs)
    sxy = sum(x * y for x, y in zip(xs, ys))
    return sxy / sx2 if sx2 else float("nan")


def ols_with_intercept(rows):
    """Ordinary least squares y = b0 + b1*x1 + b2*x2."""
    n = len(rows)
    if n < 4:
        return None
    X = [[1.0, math.log(f), math.log(r)] for (_, f, r, _) in rows]
    y = [math.log(lam) for (_, _, _, lam) in rows]
    # Normal equations for three parameters.
    XtX = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(3)] for a in range(3)]
    Xty = [sum(X[i][a] * y[i] for i in range(n)) for a in range(3)]
    # Gauss-Jordan solve with partial pivoting.
    M = [row[:] + [Xty[i]] for i, row in enumerate(XtX)]
    for col in range(3):
        piv = max(range(col, 3), key=lambda rr: abs(M[rr][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        if abs(pv) < 1e-300:
            return None
        for j in range(col, 4):
            M[col][j] /= pv
        for rr in range(3):
            if rr == col:
                continue
            fac = M[rr][col]
            if fac != 0:
                for j in range(col, 4):
                    M[rr][j] -= fac * M[col][j]
    return M[0][3], M[1][3], M[2][3]


def main():
    rng = random.Random(SEED)
    all_rows = []
    curve_results = []
    crosscheck_rows = 0
    crosscheck_mismatches = 0
    reconstruction_checked = 0
    reconstruction_failures = 0

    for ci, (p, a, b, r_expected) in enumerate(CURVES):
        set_a(a)
        r = count_points(p, a, b)
        if r != r_expected or not is_prime(r) or r == p or r <= 1000:
            raise SystemExit(f"invalid curve {(p, a, b, r_expected)}: counted r={r}")
        # Choose a generator: the first affine point with nonzero y.
        P = None
        for x in range(p):
            rhs = (pow(x, 3, p) + a * x + b) % p
            if rhs == 0:
                continue
            y = mod_sqrt(rhs, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None or mul(r, P, p) is not None:
            raise SystemExit(f"generator check failed for {(p, a, b)}")
        curve_out = {"p": p, "a": a, "b": b, "r": r, "curve_bits": p.bit_length()}
        rows_for_curve = []
        for alpha in ALPHAS:
            B = int(math.floor(p ** alpha))
            if B < 1:
                B = 1
            F = points_with_x_le(p, a, b, B)
            if not F:
                raise SystemExit(f"empty factor base for {(p, a, b), B}")
            F_x = {x for (x, y) in F}
            # PairX: exact set of x-coordinates of nonzero pair sums.
            PairX = set()
            pair_candidates = {}
            for P1 in F:
                for P2 in F:
                    S = add(P1, P2, p)
                    if S is not None:
                        PairX.add(S[0])
                        pair_candidates.setdefault(S[0], []).append((S, P1, P2))
            # Deterministic distinct nonzero targets Q = [n]P.
            n_targets = min(N_TARGETS, r - 1)
            ns = rng.sample(range(1, r), n_targets)
            k = 0
            for n in ns:
                Q = mul(n, P, p)
                if Q is None:
                    continue
                ok = (Q[0] in F_x)
                if not ok:
                    for P3 in F:
                        R = add(Q, neg(P3, p), p)
                        if R is not None and R[0] in PairX:
                            ok = True
                            break
                if ok:
                    k += 1
            lo, hi = wilson(k, n_targets)
            row = {
                "p": p,
                "r": r,
                "alpha": alpha,
                "B": B,
                "F_size": len(F),
                "rate": k / n_targets,
                "k": k,
                "n": n_targets,
                "ci95_lo": lo,
                "ci95_hi": hi,
            }
            rows_for_curve.append(row)
            all_rows.append(row)
            # Reconstruct one explicit decomposition for this row.
            if k > 0:
                # Find a decomposed target and recover a triple.
                for n in ns[: min(20, n_targets)]:
                    Q = mul(n, P, p)
                    if Q is None:
                        continue
                    triple = None
                    if Q[0] in F_x:
                        R = F[0]
                        triple = (Q, R, neg(R, p))
                    else:
                        for P3 in F:
                            R = add(Q, neg(P3, p), p)
                            if R is None:
                                continue
                            for S, P1, P2 in pair_candidates.get(R[0], []):
                                if R == S:
                                    triple = (P3, P1, P2)
                                    break
                                if R == neg(S, p):
                                    triple = (P3, neg(P1, p), neg(P2, p))
                                    break
                            if triple is not None:
                                break
                    if triple is not None:
                        reconstruction_checked += 1
                        if add(add(triple[0], triple[1], p), triple[2], p) != Q:
                            reconstruction_failures += 1
                        break
            # Independent brute-force triple enumeration for small bounds.
            if alpha in BRUTE_ALPHAS:
                brute = set()
                m = len(F)
                for i in range(m):
                    Pi = F[i]
                    for j in range(m):
                        Pij = add(Pi, F[j], p)
                        if Pij is None:
                            continue
                        for l in range(m):
                            Q = add(Pij, F[l], p)
                            if Q is not None:
                                brute.add(Q)
                # Compare on the same sampled targets.
                for n in ns:
                    Q = mul(n, P, p)
                    if Q is None:
                        continue
                    pred = (Q[0] in F_x)
                    if not pred:
                        for P3 in F:
                            R = add(Q, neg(P3, p), p)
                            if R is not None and R[0] in PairX:
                                pred = True
                                break
                    if (Q in brute) != pred:
                        crosscheck_mismatches += 1
                    crosscheck_rows += 1
        curve_out["rows"] = rows_for_curve
        curve_results.append(curve_out)

    # Fit the Poisson coverage model lambda = c * |F|^3 / r on unsaturated rows.
    fit_rows = []
    for row in all_rows:
        R = row["rate"]
        if 0.001 < R < 0.995:
            lam = -math.log(1.0 - R)
            fit_rows.append((row["F_size"] ** 3 / row["r"], row["F_size"], row["r"], lam))
    c_fit = ols_no_intercept([x for x, _, _, _ in fit_rows], [lam for _, _, _, lam in fit_rows])
    # Weighted/robust uncertainty for c by bootstrap resampling of curves.
    rng2 = random.Random(SEED + 1)
    by_curve = {}
    for row in all_rows:
        by_curve.setdefault(row["p"], []).append(row)
    curve_points = []
    for p, rows in by_curve.items():
        rr = rows[0]["r"]
        good = []
        for row in rows:
            R = row["rate"]
            if 0.001 < R < 0.995:
                good.append((row["F_size"] ** 3 / rr, -math.log(1.0 - R)))
        if good:
            curve_points.append((p, good))
    boots = []
    for _ in range(400):
        sample = [rng2.choice(curve_points) for _ in curve_points]
        xs = []
        ys = []
        for _, good in sample:
            for x, y in good:
                xs.append(x)
                ys.append(y)
        if xs:
            boots.append(ols_no_intercept(xs, ys))
    boots = [v for v in boots if v == v]
    c_lo = min(boots) if boots else float("nan")
    c_hi = max(boots) if boots else float("nan")

    # Log-log fit: log(lambda) = log(c) + 3 log|F| - log r.
    log_fit = ols_with_intercept(fit_rows)
    if log_fit is not None:
        logc, slope_f, slope_r = log_fit
    else:
        logc = slope_f = slope_r = float("nan")
    # RMSE of the fitted Poisson model on unsaturated rows.
    preds = []
    obs = []
    for x, f, rr, lam in fit_rows:
        preds.append(c_fit * x)
        obs.append(lam)
    rmse = math.sqrt(sum((u - v) ** 2 for u, v in zip(preds, obs)) / len(preds)) if preds else float("nan")

    sqrt_rows = [row for row in all_rows if row["alpha"] == 0.5]
    cbrt_rows = [row for row in all_rows if row["alpha"] == 1.0 / 3.0]
    out = {
        "ok": True,
        "task": "T-10015",
        "seed": SEED,
        "n_curves": len(CURVES),
        "p_min": min(c[0] for c in CURVES),
        "p_max": max(c[0] for c in CURVES),
        "n_targets_max": N_TARGETS,
        "alphas": list(ALPHAS),
        "rate_sqrt": {
            "min": min(row["rate"] for row in sqrt_rows),
            "max": max(row["rate"] for row in sqrt_rows),
            "mean": sum(row["rate"] for row in sqrt_rows) / len(sqrt_rows),
        },
        "rate_cbrt": {
            "min": min(row["rate"] for row in cbrt_rows),
            "max": max(row["rate"] for row in cbrt_rows),
            "mean": sum(row["rate"] for row in cbrt_rows) / len(cbrt_rows),
        },
        "fit_c": c_fit,
        "fit_c_bootstrap_min": c_lo,
        "fit_c_bootstrap_max": c_hi,
        "fit_loglog_intercept_logc": logc,
        "fit_loglog_slope_logF": slope_f,
        "fit_loglog_slope_logr": slope_r,
        "fit_rmse_lambda": rmse,
        "n_unsaturated_rows": len(fit_rows),
        "crosscheck_rows": crosscheck_rows,
        "crosscheck_mismatches": crosscheck_mismatches,
        "reconstruction_checked": reconstruction_checked,
        "reconstruction_failures": reconstruction_failures,
        "curves": curve_results,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
