#!/usr/bin/env python3
"""
Deterministic verification for T-10240:
Non-anomalous Z/p^2Z formal-group splitting and residue uniformity on
prime-order E(F_p).

Everything is pure Python (plus mpmath for the chi-square survival function).
No untrusted code is imported or executed.  Arithmetic in E(Z/p^2Z) uses the
complete projective addition formulas of Renes-Costello-Batina (2016),
Algorithm 4, for short Weierstrass curves Y^2 Z = X^3 + a X Z^2 + b Z^3.
The formulas are evaluated modulo p^2 and are valid for p > 3 because 2,3 are
units modulo p^2 and the discriminant is a unit.
"""

import json
import math
import time

from mpmath import mp, gammainc, inf


# ----------------------------------------------------------------------------
# Basic integer helpers
# ----------------------------------------------------------------------------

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


def curve_order(p, a, b):
    """Exact #E(F_p) by the Legendre-symbol point count."""
    s = 0
    exp = (p - 1) // 2
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        if v == 0:
            s += 1
        elif pow(v, exp, p) == 1:
            s += 2
    return s + 1


def affine_points(p, a, b):
    """All affine points of E/F_p via a square-root table."""
    roots = [[] for _ in range(p)]
    for y in range(p):
        roots[y * y % p].append(y)
    pts = []
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        for y in roots[rhs]:
            pts.append((x, y))
    return pts


# ----------------------------------------------------------------------------
# Complete projective arithmetic over Z/p^2Z (RCB-2016 Algorithm 4)
# ----------------------------------------------------------------------------

def rcb_add(P, Q, a, b, mod):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = 3 * b
    t0 = X1 * X2 % mod
    t1 = Y1 * Y2 % mod
    t2 = Z1 * Z2 % mod
    t3 = (X1 + Y1) % mod
    t4 = (X2 + Y2) % mod
    t3 = t3 * t4 % mod
    t4 = (t0 + t1) % mod
    t3 = (t3 - t4) % mod
    t4 = (X1 + Z1) % mod
    t5 = (X2 + Z2) % mod
    t4 = t4 * t5 % mod
    t5 = (t0 + t2) % mod
    t4 = (t4 - t5) % mod
    t5 = (Y1 + Z1) % mod
    X3 = (Y2 + Z2) % mod
    t5 = t5 * X3 % mod
    X3 = (t1 + t2) % mod
    t5 = (t5 - X3) % mod
    Z3 = a * t4 % mod
    X3 = b3 * t2 % mod
    Z3 = (X3 + Z3) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = X3 * Z3 % mod
    t1 = (t0 + t0) % mod
    t1 = (t1 + t0) % mod
    t2 = a * t2 % mod
    t4 = b3 * t4 % mod
    t1 = (t1 + t2) % mod
    t2 = (t0 - t2) % mod
    t2 = a * t2 % mod
    t4 = (t4 + t2) % mod
    t0 = t1 * t4 % mod
    Y3 = (Y3 + t0) % mod
    t0 = t5 * t4 % mod
    X3 = t3 * X3 % mod
    X3 = (X3 - t0) % mod
    t0 = t3 * t1 % mod
    Z3 = t5 * Z3 % mod
    Z3 = (Z3 + t0) % mod
    return (X3, Y3, Z3)


def rcb_neg(P, mod):
    return (P[0] % mod, (-P[1]) % mod, P[2] % mod)


def rcb_mul(P, n, a, b, mod):
    R = (0, 1, 0)  # identity O
    B = P
    while n > 0:
        if n & 1:
            R = rcb_add(R, B, a, b, mod)
        n >>= 1
        if n:
            B = rcb_add(B, B, a, b, mod)
    return R



def crosscheck_rcb(p, a, b, pts):
    """Independent affine-vs-RCB cross-check over Z/p^2 where denominators are units."""
    mod = p * p
    sample = [hensel_lift(x, y, p, a, b) for (x, y) in pts[:8]]
    checks = 0
    for P in sample:
        for Q in sample:
            R = rcb_add(P, Q, a, b, mod)
            assert on_curve_projective(R, a, b, mod)
            # compare with affine chord law when it is defined over Z/p^2
            x1, y1 = P[0], P[1]
            x2, y2 = Q[0], Q[1]
            if P == Q:
                den = (2 * y1) % mod
                if den % p == 0:
                    continue
                lam = (3 * x1 * x1 + a) * pow(den, -1, mod) % mod
            else:
                dx = (x2 - x1) % mod
                if dx % p == 0:
                    # includes P = -Q and lifts congruent mod p
                    if (x2 - x1) % mod == 0 and (y1 + y2) % mod == 0:
                        assert is_identity_projective(R, p)
                        checks += 1
                    continue
                lam = (y2 - y1) * pow(dx, -1, mod) % mod
            x3 = (lam * lam - x1 - x2) % mod
            y3 = (lam * (x1 - x3) - y1) % mod
            # R must be projectively (x3:y3:1)
            if R[2] % p == 0:
                # only possible if affine sum is at infinity, which cannot happen here
                raise AssertionError("unexpected infinity in crosscheck")
            zi = pow(R[2], -1, mod)
            assert R[0] * zi % mod == x3 and R[1] * zi % mod == y3
            checks += 1
    return checks

# ----------------------------------------------------------------------------
# Lifting, formal-group residue, and curve certification
# ----------------------------------------------------------------------------

def hensel_lift(x, y, p, a, b):
    """Naive Hensel lift of (x,y) in [0,p-1]^2 to y~ mod p^2 with x~=x."""
    mod = p * p
    inv2y = pow((2 * y) % p, -1, p)
    resid = (x * x * x + a * x + b - y * y) % mod
    # resid is divisible by p as an integer residue mod p^2
    delta = (resid // p) * inv2y % p
    yt = (y + p * delta) % mod
    return (x % mod, yt, 1)


def on_curve_projective(P, a, b, mod):
    X, Y, Z = P
    return (Y * Y * Z - (X * X * X + a * X * Z * Z + b * Z * Z * Z)) % mod == 0


def is_identity_projective(P, p):
    """Exact test for O=(0:1:0) on the smooth model over Z/p^2Z."""
    mod = p * p
    X, Y, Z = P
    return X % mod == 0 and Z % mod == 0 and Y % p != 0


def formal_residue(R, p):
    """
    Given R=[r]P~ in the kernel of reduction, extract
        L = (1/p) * (-X Y^{-1} mod p^2) mod p.
    Returns (L, diagnostics).
    """
    mod = p * p
    X, Y, Z = R
    assert Y % p != 0, "Y not a unit at reduction"
    invY = pow(Y, -1, mod)
    t = (-X * invY) % mod
    assert t % p == 0, "formal parameter not divisible by p"
    L = (t // p) % p
    return L, {"X_mod_p": X % p, "Z_mod_p": Z % p, "Z_mod_p2": Z % mod, "t_id": t}


def chi2_sf(x, df):
    """Upper-tail survival function of chi-square(df)."""
    if x <= 0:
        return 1.0
    return float(gammainc(mp.mpf(df) / 2, mp.mpf(x) / 2, inf, regularized=True))


def pick_curve(p):
    """Deterministic prime-order non-anomalous curve with r>p (when possible)."""
    # Small deterministic search over (a,b) with small a.
    for a in [0, 1, 2, 3, 5, 7]:
        for b in range(1, p):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            N = curve_order(p, a, b)
            if N != p and N > p and is_prime(N):
                return (a, b, N)
    # Fallback if no r>p curve is found quickly (still non-anomalous prime order)
    for a in [0, 1, 2, 3, 5, 7]:
        for b in range(1, p):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            N = curve_order(p, a, b)
            if N != p and is_prime(N):
                return (a, b, N)
    raise RuntimeError("no prime-order curve found for p=%d" % p)


def verify_curve(p, a, b, r):
    mod = p * p
    pts = affine_points(p, a, b)
    assert len(pts) == r - 1, (p, len(pts), r)
    rcb_crosschecks = crosscheck_rcb(p, a, b, pts)

    # Precompute k = r^{-1} mod p
    k = pow(r, -1, p)
    assert (k * r) % p == 1

    Lmap = {}
    violations = {
        "kernel_membership": 0,
        "Y_unit": 0,
        "Z_p2_zero": 0,
        "corrected_torsion": 0,
        "corrected_curve": 0,
        "r_lift_curve": 0,
        "on_curve_lift": 0,
    }
    max_scalar_bits = 0
    for (x, y) in pts:
        Pt = hensel_lift(x, y, p, a, b)
        if not on_curve_projective(Pt, a, b, mod):
            violations["on_curve_lift"] += 1
            continue
        R = rcb_mul(Pt, r, a, b, mod)
        if not on_curve_projective(R, a, b, mod):
            violations["r_lift_curve"] += 1
        X, Y, Z = R
        if Y % p == 0:
            violations["Y_unit"] += 1
            continue
        if X % p != 0 or Z % p != 0:
            violations["kernel_membership"] += 1
            continue
        if Z % mod != 0:
            violations["Z_p2_zero"] += 1
        Lval, _ = formal_residue(R, p)
        Lmap[(x, y)] = Lval

        # Corrected lift: Phat = Ptilde - [k]([r]Ptilde)
        S = rcb_mul(R, k, a, b, mod)
        Phat = rcb_add(Pt, rcb_neg(S, mod), a, b, mod)
        if not on_curve_projective(Phat, a, b, mod):
            violations["corrected_curve"] += 1
        Rhat = rcb_mul(Phat, r, a, b, mod)
        if not is_identity_projective(Rhat, p):
            violations["corrected_torsion"] += 1

    assert len(Lmap) == r - 1

    # Negation antisymmetry
    antisym_viol = 0
    for (x, y), Lval in Lmap.items():
        neg_pt = (x, (-y) % p)
        if neg_pt not in Lmap:
            antisym_viol += 1
        elif Lmap[neg_pt] != (-Lval) % p:
            antisym_viol += 1

    # Counts over all affine points = L(nP), n=1..r-1
    counts = [0] * p
    for Lval in Lmap.values():
        counts[Lval] += 1
    N = r - 1
    expected = N / p
    chi2 = sum((c - expected) ** 2 / expected for c in counts)
    df = p - 1
    pval = chi2_sf(chi2, df)

    # Correlation rho(n, L(nP)) along a generator P (any nonzero point)
    G = pts[0]
    # Build multiples nG in E(F_p) using affine group law
    # Precompute inverses mod p via pow (p <= 1009, r <= ~1013)
    def aff_add_mod(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P == Q:
            lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    ns = []
    ls = []
    cur = None
    for n in range(1, r):
        cur = aff_add_mod(cur, G)
        ns.append(n)
        ls.append(Lmap[cur])

    mean_n = sum(ns) / N
    mean_l = sum(ls) / N
    cov = sum((ns[i] - mean_n) * (ls[i] - mean_l) for i in range(N))
    var_n = sum((n - mean_n) ** 2 for n in ns)
    var_l = sum((l - mean_l) ** 2 for l in ls)
    rho = cov / math.sqrt(var_n * var_l) if var_n > 0 and var_l > 0 else 0.0
    threshold = 3.0 / math.sqrt(r)
    rho_pass = abs(rho) <= threshold

    return {
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "affine_points": N,
        "expected_per_bin": expected,
        "chi2": chi2,
        "df": df,
        "chi2_pvalue": pval,
        "chi2_pass": pval > 0.01,
        "rho": rho,
        "rho_threshold": threshold,
        "rho_pass": rho_pass,
        "zeros": counts.count(0),
        "max_bin": max(counts),
        "min_bin": min(counts),
        "antisym_violations": antisym_viol,
        "violations": violations,
        "rcb_affine_crosschecks": rcb_crosschecks,
        "all_exact_ok": all(v == 0 for v in violations.values()) and antisym_viol == 0,
    }


def main():
    t0 = time.time()
    primes = [101, 127, 157, 191, 227, 317, 409, 523, 643, 769, 887, 1009]
    results = []
    for p in primes:
        a, b, r = pick_curve(p)
        res = verify_curve(p, a, b, r)
        results.append(res)
        print(
            "p=%4d a=%d b=%d r=%4d chi2=%8.2f df=%4d pval=%.4f rho=%+.5f thr=%.5f anti=%d %s"
            % (
                res["p"], res["a"], res["b"], res["r"], res["chi2"], res["df"],
                res["chi2_pvalue"], res["rho"], res["rho_threshold"],
                res["antisym_violations"], "OK" if res["all_exact_ok"] else "FAIL",
            ),
            flush=True,
        )

    n_curves = len(results)
    exact_all = all(res["all_exact_ok"] for res in results)
    n_chi2 = sum(1 for res in results if res["chi2_pass"])
    n_rho = sum(1 for res in results if res["rho_pass"])
    n_curves_pass = sum(1 for res in results if res["chi2_pass"] and res["rho_pass"])
    hypothesis_supported = (
        exact_all
        and n_chi2 >= math.ceil(0.8 * n_curves)
        and n_rho == n_curves
    )
    summary = {
        "ok": bool(exact_all and hypothesis_supported),
        "curves_tested": n_curves,
        "exact_all_pass": exact_all,
        "chi2_pass_count": n_chi2,
        "chi2_threshold_count": math.ceil(0.8 * n_curves),
        "rho_pass_count": n_rho,
        "hypothesis_supported": hypothesis_supported,
        "elapsed_s": round(time.time() - t0, 3),
        "curves": results,
    }
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
