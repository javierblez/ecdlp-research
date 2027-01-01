#!/usr/bin/env python3
"""T-10956: LLL simultaneous Diophantine approximation pseudorandomness of
consecutive scalar-multiple x-coordinates on prime-order elliptic curves.

Pure Python 3 (stdlib only). For each of four certified non-anomalous
prime-order curves E_i(F_{p_i}) : y^2 = x^3 + a_i x + b_i with prime order
r_i and generator P_i:
  * certify nonsingularity (Legendre point counting), primality of r_i,
    P_i on curve, and [r_i]P_i = O;
  * for m in {3, 5}: build N = 200 consecutive-orbit lattices from
    SHA256-derived scalars k_s and N = 200 uniform-control lattices;
  * run exact rational LLL (delta = 3/4) on each (m+1)x(m+1) Diophantine
    lattice det = p_i^m; verify v_j == v_0*x_j (mod p_i) and the Hermite
    bound ||b_1||_2 <= 2^(m/4) * p_i^(m/(m+1)) with zero violations;
  * compare gamma = ||b_1||_2 / p_i^(m/(m+1)) distributions between
    curve-orbit and uniform-control ensembles via Welch's t-test and the
    two-sample Kolmogorov-Smirnov test.

Hypothesis SUPPORTED iff max |t_Welch| < 3.0 AND min p_KS > 0.005 over
all 8 (E_i, m) pairs (3200 lattices total).

Usage: python3 verify_t10956.py
"""

import hashlib
import json
import math
import statistics
from fractions import Fraction

# ------------------------------------------------------------------ curves
CURVES = [
    # (p, a, b, r, Px, Py)
    (10007, 1, 28, 9851, 2, 4582),
    (15013, 1, 35, 15073, 0, 3822),
    (20011, 1, 36, 19927, 0, 6),
    (30011, 1, 15, 29833, 0, 7759),
]

N = 200          # samples per (curve, m) ensemble
MS = (3, 5)      # lattice dimensions m
DELTA = Fraction(3, 4)


# ------------------------------------------------------------------ primes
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


# ------------------------------------------------------------------ elliptic curve arithmetic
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, a):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        n >>= 1
    return R


def certify_curve(p, a, b, r_listed, P):
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    nonsingular = disc != 0
    # exact Legendre-symbol point counting: #E = 1 + sum_x (1 + chi(x^3+a*x+b))
    total_affine = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        total_affine += 1 + legendre(rhs, p)
    order = total_affine + 1  # + point at infinity
    prime_order = is_prime(order)
    non_anomalous = order != p
    on_curve = (P is None) or (
        (pow(P[1], 2, p) - (pow(P[0], 3, p) + a * P[0] + b)) % p == 0
    )
    rP = ec_mul(r_listed, P, p, a) if on_curve else None
    rP_is_O = rP is None
    return {
        "p": p, "a": a, "b": b, "r_listed": r_listed, "r_computed": order,
        "nonsingular": nonsingular, "prime_order": prime_order,
        "non_anomalous": non_anomalous, "on_curve": on_curve,
        "rP_is_O": rP_is_O, "P": P,
    }


# ------------------------------------------------------------------ scalars
def sha_int(tag, p, m, s, j=None):
    parts = ["D06-", tag, "-", str(p), "-", str(m), "-", str(s)]
    if j is not None:
        parts += ["-", str(j)]
    h = hashlib.sha256("".join(parts).encode("utf-8")).digest()
    return int.from_bytes(h, "big")


def curve_scalars(p, r, m):
    return [1 + (sha_int("sim", p, m, s) % (r - m)) for s in range(N)]


def control_tuple(p, m, s):
    return [sha_int("ctrl", p, m, s, j) % p for j in range(1, m + 1)]


# ------------------------------------------------------------------ exact rational LLL (delta = 3/4)
def gram_schmidt(B, n):
    """Exact Gram-Schmidt over Fractions. Returns (mu, normsq) with
    mu[i][j] = <b_i, b_j*>/<b_j*, b_j*> for j < i, normsq[j] = ||b_j*||^2."""
    mu = [[Fraction(0)] * n for _ in range(n)]
    normsq = [Fraction(0)] * n
    ort = [None] * n
    for i in range(n):
        bi = [Fraction(x) for x in B[i]]
        ort[i] = bi[:]
        for j in range(i):
            if normsq[j] == 0:
                mu[i][j] = Fraction(0)
            else:
                mu[i][j] = sum(bi[t] * ort[j][t] for t in range(n)) / normsq[j]
            for t in range(n):
                ort[i][t] -= mu[i][j] * ort[j][t]
        normsq[i] = sum(v * v for v in ort[i])
    return mu, normsq


def lll_reduce(B, n, delta):
    """Exact rational LLL (delta = 3/4). B: list of n integer row vectors
    (length n). Returns reduced basis (list of lists of int).

    Size reduction updates the mu[k] row incrementally (exact: b_k* and
    ||b_k*||^2 are unchanged by size reduction). The full Gram-Schmidt is
    recomputed only after swaps, which are rare. Bit-for-bit identical to
    the standard exact Fraction-GSO LLL."""
    B = [[Fraction(x) for x in row] for row in B]
    mu, normsq = gram_schmidt(B, n)
    half = Fraction(1, 2)
    k = 1
    while k < n:
        # size reduce b_k by b_{k-1}, ..., b_0 (incremental mu[k] update)
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = round(mu[k][j])  # Fraction -> nearest int
                if q != 0:
                    Bj = B[j]
                    Bk = B[k]
                    for t in range(n):
                        Bk[t] -= q * Bj[t]
                    mu[k][j] -= q
                    muj = mu[j]
                    for i in range(j):
                        mu[k][i] -= q * muj[i]
        # Lovász condition
        if normsq[k] >= (delta - mu[k][k - 1] ** 2) * normsq[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, normsq = gram_schmidt(B, n)
            k = max(k - 1, 1)
    return [[int(x) for x in row] for row in B]


def lattice_basis(xs, p, m):
    """Rows: (1, x_1, ..., x_m) and p * e_j."""
    B = [[1] + xs]
    for j in range(m):
        row = [0] * (m + 1)
        row[1 + j] = p
        B.append(row)
    return B


def norm2(v):
    return sum(x * x for x in v)


# ------------------------------------------------------------------ statistics
def welch_t(xs, ys):
    nx, ny = len(xs), len(ys)
    mx = statistics.mean(xs)
    my = statistics.mean(ys)
    vx = statistics.variance(xs) if nx > 1 else 0.0
    vy = statistics.variance(ys) if ny > 1 else 0.0
    se = vx / nx + vy / ny
    t = (mx - my) / math.sqrt(se) if se > 0 else 0.0
    df = (se * se) / ((vx / nx) ** 2 / (nx - 1) + (vy / ny) ** 2 / (ny - 1)) if se > 0 else float("inf")
    return t, df, mx, my, vx, vy


def ks2_pvalue(xs, ys):
    """Two-sample Kolmogorov-Smirnov p-value (exact-ish via asymptotic
    Kolmogorov distribution, accurate for n=m=200)."""
    xs_s = sorted(xs)
    ys_s = sorted(ys)
    nx, ny = len(xs_s), len(ys_s)
    i = j = 0
    D = 0.0
    while i < nx or j < ny:
        if i < nx and (j == ny or xs_s[i] <= ys_s[j]):
            i += 1
        else:
            j += 1
        Fn = i / nx
        Gm = j / ny
        D = max(D, abs(Fn - Gm))
    lam = D * math.sqrt(nx * ny / (nx + ny))
    # Kolmogorov distribution: Q_KS(lambda) = 2 * sum_{j>=1} (-1)^(j-1) e^{-2 j^2 lambda^2}
    total = 0.0
    sign = 1.0
    jj = 1
    while True:
        term = math.exp(-2.0 * jj * jj * lam * lam)
        total += sign * term
        sign = -sign
        jj += 1
        if term < 1e-17 or jj > 200:
            break
    p = 2.0 * total
    return min(1.0, max(0.0, p)), D


# ------------------------------------------------------------------ main
def main():
    results = []
    total_violations = 0
    total_lattices = 0

    for (p, a, b, r_listed, Px, Py) in CURVES:
        cert = certify_curve(p, a, b, r_listed, (Px, Py))
        assert all([
            cert["nonsingular"], cert["prime_order"], cert["non_anomalous"],
            cert["on_curve"], cert["rP_is_O"], cert["r_computed"] == r_listed
        ]), cert
        P = (Px, Py)

        for m in MS:
            # ---- curve-orbit ensemble
            gammas_orbit = []
            viol_orbit = 0
            scalars = curve_scalars(p, r_listed, m)
            for s in range(N):
                k = scalars[s]
                xs = []
                Q = ec_mul(k, P, p, a)
                for t in range(m):
                    xs.append(Q[0])
                    Q = ec_add(Q, P, p, a)  # Q -> [k+t+1]P
                B = lattice_basis(xs, p, m)
                R = lll_reduce(B, m + 1, DELTA)
                b1 = R[0]
                v0 = b1[0]
                # invariant: v_j == v_0 * x_j (mod p)
                ok_inv = all((b1[1 + j] - v0 * xs[j]) % p == 0 for j in range(m))
                if not ok_inv:
                    viol_orbit += 1
                # Hermite bound: ||b_1|| <= 2^(m/4) * p^(m/(m+1))
                bound = (2 ** (m / 4.0)) * (p ** (m / (m + 1.0)))
                norm = math.sqrt(norm2(b1))
                if norm > bound * (1 + 1e-12):
                    viol_orbit += 1
                gamma = norm / (p ** (m / (m + 1.0)))
                gammas_orbit.append(gamma)

            # ---- uniform-control ensemble
            gammas_ctrl = []
            viol_ctrl = 0
            for s in range(N):
                us = control_tuple(p, m, s)
                B = lattice_basis(us, p, m)
                R = lll_reduce(B, m + 1, DELTA)
                b1 = R[0]
                v0 = b1[0]
                ok_inv = all((b1[1 + j] - v0 * us[j]) % p == 0 for j in range(m))
                if not ok_inv:
                    viol_ctrl += 1
                bound = (2 ** (m / 4.0)) * (p ** (m / (m + 1.0)))
                norm = math.sqrt(norm2(b1))
                if norm > bound * (1 + 1e-12):
                    viol_ctrl += 1
                gamma = norm / (p ** (m / (m + 1.0)))
                gammas_ctrl.append(gamma)

            t, df, mo, mc, vo, vc = welch_t(gammas_orbit, gammas_ctrl)
            pks, Dks = ks2_pvalue(gammas_orbit, gammas_ctrl)

            total_violations += viol_orbit + viol_ctrl
            total_lattices += 2 * N

            results.append({
                "p": p, "m": m, "N": N,
                "gamma_orbit_mean": statistics.mean(gammas_orbit),
                "gamma_orbit_sd": statistics.stdev(gammas_orbit),
                "gamma_ctrl_mean": statistics.mean(gammas_ctrl),
                "gamma_ctrl_sd": statistics.stdev(gammas_ctrl),
                "welch_t": t, "welch_df": df,
                "ks_pvalue": pks, "ks_D": Dks,
                "violations_orbit": viol_orbit,
                "violations_ctrl": viol_ctrl,
                "bound_ok_orbit": N - viol_orbit,
                "bound_ok_ctrl": N - viol_ctrl,
            })

    max_t = max(abs(r["welch_t"]) for r in results)
    min_pks = min(r["ks_pvalue"] for r in results)
    max_viol = max(r["violations_orbit"] + r["violations_ctrl"] for r in results)
    t_bound_ok = max_t < 3.0
    ks_bound_ok = min_pks > 0.005
    supported = (total_violations == 0) and t_bound_ok and ks_bound_ok
    verdict = "supports" if supported else "refutes"

    # ---------------- report
    lines = []
    lines.append("# T-10956 Verification Report")
    lines.append("")
    lines.append("Task: T-10956 — LLL simultaneous Diophantine approximation pseudorandomness")
    lines.append("of consecutive scalar-multiple x-coordinates on prime-order elliptic curves.")
    lines.append("Method: exact pure-Python 3 (stdlib only) rational LLL (delta = 3/4).")
    lines.append("")
    lines.append("## Curve certification (exact Legendre-symbol point counting)")
    lines.append("| p | a | b | r (listed) | r (computed) | nonsingular | prime order | non-anomalous | P on curve | [r]P = O | match |")
    for c in [certify_curve(p, a, b, r_listed, (Px, Py)) for (p, a, b, r_listed, Px, Py) in CURVES]:
        lines.append("| %d | %d | %d | %d | %d | %s | %s | %s | %s | %s | %s |" % (
            c["p"], c["a"], c["b"], c["r_listed"], c["r_computed"], c["nonsingular"],
            c["prime_order"], c["non_anomalous"], c["on_curve"], c["rP_is_O"],
            "yes" if c["r_computed"] == c["r_listed"] else "NO"))
    lines.append("")
    lines.append("All four curves verified nonsingular, non-anomalous, of exact listed prime order,")
    lines.append("with listed generator on curve and [r_i]P_i = O.")
    lines.append("")
    lines.append("## LLL invariants (delta = 3/4, exact rational arithmetic)")
    lines.append("Lattices: 4 curves x 2 dimensions m in {3,5} x 200 orbit + 200 controls = 3200.")
    lines.append("Invariant 1: v_j == v_0 * x_j (mod p_i) for every reduced first basis vector.")
    lines.append("Invariant 2: ||b_1||_2 <= 2^(m/4) * p_i^(m/(m+1)) (LLL Hermite bound).")
    lines.append("")
    lines.append("| p | m | ensemble | violations | checked |")
    for r in results:
        lines.append("| %d | %d | curve-orbit | %d | %d |" % (r["p"], r["m"], r["violations_orbit"], N))
        lines.append("| %d | %d | uniform control | %d | %d |" % (r["p"], r["m"], r["violations_ctrl"], N))
    lines.append("")
    lines.append("Total invariant violations across all 3200 lattices: %d." % total_violations)
    lines.append("")
    lines.append("## Gamma statistics and pseudorandomness tests")
    lines.append("gamma = ||b_1||_2 / p_i^(m/(m+1)); N = 200 per ensemble.")
    lines.append("| p | m | orbit mean | orbit sd | ctrl mean | ctrl sd | Welch t | Welch df | KS p-value | KS D | |t|<3.0 | p_KS>0.005 |")
    for r in results:
        lines.append("| %d | %d | %.8f | %.8f | %.8f | %.8f | %+.6f | %.1f | %.8f | %.6f | %s | %s |" % (
            r["p"], r["m"], r["gamma_orbit_mean"], r["gamma_orbit_sd"],
            r["gamma_ctrl_mean"], r["gamma_ctrl_sd"], r["welch_t"], r["welch_df"],
            r["ks_pvalue"], r["ks_D"],
            "yes" if abs(r["welch_t"]) < 3.0 else "NO",
            "yes" if r["ks_pvalue"] > 0.005 else "NO"))
    lines.append("")
    lines.append("max_p,m |t_Welch| = %+.6f  (bound < 3.0: %s)" % (max_t, "PASS" if t_bound_ok else "FAIL"))
    lines.append("min_p,m p_KS = %.8f  (bound > 0.005: %s)" % (min_pks, "PASS" if ks_bound_ok else "FAIL"))
    lines.append("")
    lines.append("## Statistical bounds")
    bounds = {
        "zero invariant violations over 3200 LLL reductions": total_violations == 0,
        "max |t_Welch| < 3.0 over 8 pairs": t_bound_ok,
        "min p_KS > 0.005 over 8 pairs": ks_bound_ok,
    }
    for name, held in bounds.items():
        lines.append("- %s: %s" % (name, "PASS" if held else "FAIL"))
    lines.append("")
    lines.append("## Verdict: %s" % verdict.upper())
    lines.append("")
    if verdict == "supports":
        lines.append("Consecutive scalar-multiple x-coordinate tuples on these prime-order curves")
        lines.append("exhibit no simultaneous Diophantine approximation bias detectable by exact")
        lines.append("LLL (delta = 3/4) relative to uniform F_p^m controls: all Hermite/congruence")
        lines.append("invariants hold with zero violations, and the gamma distributions are")
        lines.append("statistically indistinguishable (max |t| < 3.0, min p_KS > 0.005).")
        lines.append("Hypothesis SUPPORTED.")
    else:
        lines.append("At least one statistical bound is violated; hypothesis REFUTED.")
    lines.append("")
    lines.append("## Reproduce")
    lines.append("```")
    lines.append("cd /workspace/T-10956")
    lines.append("python3 verify_t10956.py")
    lines.append("```")
    lines.append("Expected: zero invariant violations; verdict supports.")

    report = "\n".join(lines) + "\n"
    with open("REPORT.md", "w") as fh:
        fh.write(report)

    outcome = {
        "task": "T-10956",
        "verdict": verdict,
        "curves_certified": 4,
        "lattices_total": total_lattices,
        "invariant_violations": total_violations,
        "max_abs_welch_t": max_t,
        "min_ks_pvalue": min_pks,
        "bounds": bounds,
        "pairs": results,
    }
    with open("outcome.json", "w") as fh:
        json.dump(outcome, fh, indent=2)

    print("=== T-10956 results ===")
    print("curves certified: 4/4 (nonsingular, prime order, non-anomalous, P on curve, [r]P = O)")
    print("lattices reduced: %d (1600 orbit + 1600 control)" % total_lattices)
    print("invariant violations: %d" % total_violations)
    print("max |t_Welch| = %+.6f (bound < 3.0: %s)" % (max_t, t_bound_ok))
    print("min p_KS = %.8f (bound > 0.005: %s)" % (min_pks, ks_bound_ok))
    for name, held in bounds.items():
        print("  %s: %s" % (name, "PASS" if held else "FAIL"))
    print("VERDICT: %s" % verdict.upper())
    print(json.dumps({"ok": True, "verdict": verdict, "max_abs_t": round(max_t, 6),
                      "min_ks_pvalue": round(min_pks, 8), "violations": total_violations}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
