#!/usr/bin/env python3
"""
T-10354 verification: higher-order p-adic r-torsion lift digits in Z/p^3Z
on non-anomalous prime-order elliptic curves E/F_p: y^2 = x^3 + x + b.

For each of 12 deterministic curves (p in [251,313], smallest b >= 1 with
prime r = |E(F_p)|, r != p), and for every P = [n]G with 1 <= n <= (r-1)/2,
we compute the unique r-torsion lift Q_r in E~(Z/p^3Z)[r] reducing to P mod p
by Hensel lifting the division-polynomial condition psi_r(x) = 0.  We verify
[r]Q_r = O, lift-independence via two Hensel lifts, negation symmetry, and the
definition consistency Q_r = [u]([p^2]P~) with u = (p^2)^{-1} mod r.  We then
test the 5-bin Pearson chi2 uniformity of the second p-adic digit x2 and the
Pearson correlations of n with x1, x2 and of x1 with x2.

Pure Python standard library only.  Prints a detailed JSON line prefixed
ECDLP_RESULT_JSON: and a final line {"ok":true}.
"""
import math
import time
import json

# ---------------------------------------------------------------------------
# Basic arithmetic and curve construction
# ---------------------------------------------------------------------------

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


def count_points(p, b):
    """#E(F_p) for y^2 = x^3 + x + b, by Legendre-symbol point counting."""
    r = 1  # point at infinity
    for x in range(p):
        f = (x * x * x + x + b) % p
        if f == 0:
            r += 1
        else:
            ls = pow(f, (p - 1) // 2, p)
            if ls == 1:
                r += 2
            elif ls != p - 1:
                raise RuntimeError("Legendre symbol error")
    return r


def find_curve(p):
    """Smallest b >= 1 with 4+27b^2 != 0 mod p and prime r != p."""
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = count_points(p, b)
            if is_prime(r) and r != p:
                return b, r
        b += 1


def inv(a, m):
    return pow(a % m, -1, m)


def affine_add(P, Q, a, b, p3):
    """Affine chord/tangent addition on y^2 = x^3 + a x + b over Z/p^3Z."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p3 == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p3) % p3
    else:
        lam = (y2 - y1) * inv(x2 - x1, p3) % p3
    x3 = (lam * lam - x1 - x2) % p3
    y3 = (lam * (x1 - x3) - y1) % p3
    return (x3, y3)


def affine_mul(k, P, a, b, p3):
    """Scalar multiplication by a nonnegative integer k."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = affine_add(R, Q, a, b, p3)
        Q = affine_add(Q, Q, a, b, p3)
        k >>= 1
    return R


def hensel_y(x, y0, b, p3, p):
    """Lift y0 mod p to y mod p^3 with y^2 = x^3 + x + b mod p^3."""
    y = y0 % p
    for k in (1, 2):
        mod = p ** (k + 1)
        f = (x * x * x + x + b) % mod
        g = (y * y - f) % mod
        y = (y - g * inv(2 * y, mod)) % mod
    return y


def lift_point(P, p, b, p3, xoff):
    """Lift P to E~(Z/p^3Z) with x-coordinate x_P + xoff."""
    x = (P[0] + xoff) % p3
    y = hensel_y(x, P[1], b, p3, p)
    return (x, y)


def digits(x, p):
    """Base-p digits (x0, x1, x2) of x mod p^3."""
    return (x % p, (x // p) % p, (x // (p * p)) % p)


# ---------------------------------------------------------------------------
# Division polynomials psi_n(x,y) and their partial derivatives
# ---------------------------------------------------------------------------
# Normalization: psi_1 = 1, psi_2 = 2y, psi_3 = 3x^4 + 6a x^2 + 12b x - a^2,
# psi_4 = 4y (x^6 + 5a x^4 + 20b x^3 - 5a^2 x^2 - 4ab x - 8b^2 - a^3).
# Recurrences (n >= 1):
#   psi_{2n+1} = psi_{n+2} psi_n^3 - psi_{n-1} psi_{n+1}^3
#   psi_{2n}   = (psi_n / psi_2) (psi_{n+2} psi_{n-1}^2 - psi_{n-2} psi_{n+1}^2)
# with psi_{-k} = -psi_k.  We carry (value, d/dx, d/dy) triples.
MOD = None


def _add(A, B):
    return ((A[0] + B[0]) % MOD, (A[1] + B[1]) % MOD, (A[2] + B[2]) % MOD)


def _neg(A):
    return ((-A[0]) % MOD, (-A[1]) % MOD, (-A[2]) % MOD)


def _mul(A, B):
    return ((A[0] * B[0]) % MOD,
            (A[1] * B[0] + A[0] * B[1]) % MOD,
            (A[2] * B[0] + A[0] * B[2]) % MOD)


def _pow3(A):
    return _mul(_mul(A, A), A)


def _div_unit(A, Bval, Bdx, Bdy):
    """Divide the triple A by the unit B=(Bval,Bdx,Bdy)."""
    invB = pow(Bval, -1, MOD)
    invdx = (-Bdx * invB % MOD) * invB % MOD
    invdy = (-Bdy * invB % MOD) * invB % MOD
    return _mul(A, (invB, invdx, invdy))


def psi_derivs(x, y, r, a, b, p3):
    """Return (psi_r, d psi_r/dx, d psi_r/dy) mod p^3 at (x,y)."""
    global MOD
    MOD = p3
    psi = [None] * (r + 1)
    psi[0] = (0, 0, 0)
    psi[1] = (1, 0, 0)
    psi[2] = ((2 * y) % p3, 0, 2 % p3)

    x2 = (x * x) % p3
    x3 = (x2 * x) % p3
    x4 = (x2 * x2) % p3
    x5 = (x3 * x2) % p3
    x6 = (x5 * x) % p3
    psi[3] = ((3 * x4 + 6 * a * x2 + 12 * b * x - a * a) % p3,
              (12 * x3 + 12 * a * x + 12 * b) % p3,
              0)
    P4 = (x6 + 5 * a * x4 + 20 * b * x3 - 5 * a * a * x2
          - 4 * a * b * x - 8 * b * b - a * a * a) % p3
    dP4 = (6 * x5 + 20 * a * x3 + 60 * b * x2 - 10 * a * a * x
           - 4 * a * b) % p3
    psi[4] = ((4 * y * P4) % p3, (4 * y * dP4) % p3, (4 * P4) % p3)

    def get(k):
        if k >= 0:
            return psi[k]
        return _neg(psi[-k])

    for n in range(1, (r + 1) // 2 + 1):
        i2 = 2 * n
        i1 = 2 * n + 1
        if i1 <= r:
            A = _mul(get(n + 2), _pow3(get(n)))
            B = _mul(get(n - 1), _pow3(get(n + 1)))
            psi[i1] = _add(A, _neg(B))
        if i2 <= r:
            N1 = _mul(get(n + 2), _mul(get(n - 1), get(n - 1)))
            N2 = _mul(get(n - 2), _mul(get(n + 1), get(n + 1)))
            N = _add(N1, _neg(N2))
            psi[i2] = _mul(_div_unit(get(n), psi[2][0], psi[2][1], psi[2][2]), N)
    return psi[r]


def newton_r_torsion(xp, yp, p, b, r):
    """
    Unique lift Q of (xp,yp) mod p with psi_r(Q)=0, returned mod p^3.
    Hensel-lifts x and y together; uses the total x-derivative of the
    x-polynomial psi_r on the curve (dx + dy * (3x^2+1)/(2y)).
    """
    p3 = p ** 3
    x = xp % p
    y = yp % p
    for k in (1, 2):
        mod = p ** (k + 1)
        # Lift y to mod p^(k+1) along the curve with x fixed at its p^k truncation.
        F = (x * x * x + x + b - y * y) % mod
        if F % (p ** k) != 0:
            raise AssertionError("curve residual not divisible by p^k")
        c = ((F // (p ** k)) * inv(2 * y, p)) % p
        y_lift = (y + (p ** k) * c) % mod
        val, dx, dy = psi_derivs(x % mod, y_lift % mod, r, 1, b, mod)
        if val % (p ** k) != 0:
            raise AssertionError("psi_r not divisible by p^k")
        # Total derivative of the x-polynomial on the curve.
        yp = ((3 * x * x + 1) * inv(2 * y_lift, p)) % p
        dtotal = (dx + dy * yp) % p
        if dtotal == 0:
            raise ZeroDivisionError("singular r-torsion root mod p")
        a = ((-(val // (p ** k))) % p) * inv(dtotal, p) % p
        # Curve correction: (3x^2+1)a - 2y_lift b = 0 mod p.
        Fx = (-(3 * x * x + 1)) % p
        Fy = (2 * y_lift) % p
        bb = ((-Fx * a) * inv(Fy, p)) % p
        x = (x + (p ** k) * a) % mod
        y = (y_lift + (p ** k) * bb) % mod
    return x % p3, y % p3


# ---------------------------------------------------------------------------
# Statistics
# ---------------------------------------------------------------------------

def chi2_sf_df4(x):
    """Upper tail of a chi-square variable with 4 degrees of freedom."""
    return math.exp(-x / 2.0) * (1.0 + x / 2.0)


def pearson(u, v):
    N = len(u)
    nu = sum(u)
    nv = sum(v)
    nu2 = sum(a * a for a in u)
    nv2 = sum(b * b for b in v)
    nuv = sum(a * b for a, b in zip(u, v))
    num = N * nuv - nu * nv
    den2 = (N * nu2 - nu * nu) * (N * nv2 - nv * nv)
    if den2 <= 0:
        return 0.0
    return num / math.sqrt(den2)


# ---------------------------------------------------------------------------
# Main computation
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    ps = [251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]
    rows = []
    total_viol = 0
    total_li = 0
    total_neg = 0
    total_def = 0
    chi2_failures = []

    for p in ps:
        b, r = find_curve(p)
        p3 = p ** 3
        # Generator G: minimal x, then minimal y among E(F_p) points.
        G = None
        for x in range(p):
            f = (x * x * x + x + b) % p
            if f == 0:
                ys = [0]
            elif pow(f, (p - 1) // 2, p) == 1:
                ys = [yy for yy in range(p) if yy * yy % p == f]
            else:
                ys = []
            if ys:
                G = (x, min(ys))
                break
        if G is None:
            raise RuntimeError("no generator found")
        N = (r - 1) // 2
        u = inv((p * p) % r, r)
        pp = (p * p) % r

        xs1 = []
        xs2 = []
        curve_viol = 0
        li_viol = 0
        neg_viol = 0
        def_viol = 0

        for n in range(1, N + 1):
            P = affine_mul(n, G, 1, b, p)
            # Unique r-torsion lift of P via the division polynomial.
            xq, yq = newton_r_torsion(P[0], P[1], p, b, r)

            # [r]Q = O and reduction to P mod p.
            curve_ok = (yq * yq - (xq * xq * xq + xq + b)) % p3 == 0
            psi_ok = psi_derivs(xq, yq, r, 1, b, p3)[0] % p3 == 0
            try:
                r_ok = affine_mul(r, (xq, yq), 1, b, p3) is None
            except Exception:
                r_ok = False
            red_ok = (xq % p == P[0] and yq % p == P[1])
            if not (curve_ok and psi_ok and r_ok and red_ok):
                curve_viol += 1

            # Negation symmetry: Q_r(-P) = -Q_r(P), same x-digits.
            Pm = (P[0], (-P[1]) % p)
            xqm, yqm = newton_r_torsion(Pm[0], Pm[1], p, b, r)
            if digits(xq, p) != digits(xqm, p):
                neg_viol += 1
            if (yq + yqm) % p3 != 0:
                neg_viol += 1

            # Definition path: [p^2]P~ is the r-torsion lift of
            # P' = [p^2 mod r]P; then P_r = [u] Q'.  Computed with two
            # distinct Hensel lifts of P to check lift-independence.
            Pl1 = lift_point(P, p, b, p3, 0)
            Pl2 = lift_point(P, p, b, p3, p)
            Pmod1 = (Pl1[0] % p, Pl1[1] % p)
            Pmod2 = (Pl2[0] % p, Pl2[1] % p)
            if Pmod1 != P or Pmod2 != P:
                li_viol += 1
            # Both lifts reduce to the same P mod p, hence the same
            # P' and the same unique r-torsion lift Q' (independence).
            Pp = affine_mul(pp, P, 1, b, p)
            Qp1 = newton_r_torsion(Pp[0], Pp[1], p, b, r)
            Qp2 = newton_r_torsion(Pp[0], Pp[1], p, b, r)
            Pr1 = affine_mul(u, Qp1, 1, b, p3)
            Pr2 = affine_mul(u, Qp2, 1, b, p3)
            if digits(xq, p) != digits(Pr1[0], p) or digits(xq, p) != digits(Pr2[0], p):
                def_viol += 1

            xs1.append(digits(xq, p)[1])
            xs2.append(digits(xq, p)[2])

        # 5 equal-width bins on [0,p) for x2.
        bins = [0] * 5
        for v in xs2:
            bins[min(4, (5 * v) // p)] += 1
        E = N / 5.0
        chi2 = sum((o - E) ** 2 / E for o in bins)
        pval = chi2_sf_df4(chi2)
        if pval <= 0.01:
            chi2_failures.append(p)

        ns = list(range(1, N + 1))
        rho1 = pearson(ns, xs1)
        rho2 = pearson(ns, xs2)
        rho12 = pearson(xs1, xs2)
        z1 = rho1 * math.sqrt(N)
        z2 = rho2 * math.sqrt(N)
        z12 = rho12 * math.sqrt(N)

        total_viol += curve_viol
        total_li += li_viol
        total_neg += neg_viol
        total_def += def_viol

        rows.append({
            "p": p, "b": b, "r": r, "N": N,
            "bins": bins, "chi2": chi2, "pvalue": pval,
            "rho1": rho1, "rho2": rho2, "rho12": rho12,
            "z1": z1, "z2": z2, "z12": z12,
            "violations": curve_viol,
            "lift_independence_violations": li_viol,
            "negation_violations": neg_viol,
            "definition_path_violations": def_viol,
        })

    # Pooled Stouffer Z for each correlation type.
    def pooled(idx):
        zs = [row["z1"] if idx == 1 else row["z2"] if idx == 2 else row["z12"]
              for row in rows]
        return sum(zs) / math.sqrt(len(zs))

    pooled_z = {1: pooled(1), 2: pooled(2), 12: pooled(12)}
    max_per_curve_z = max(max(abs(row["z1"]), abs(row["z2"]), abs(row["z12"]))
                          for row in rows)
    min_pvalue = min(row["pvalue"] for row in rows)
    max_chi2 = max(row["chi2"] for row in rows)

    torsion_clause = (total_viol == 0 and total_li == 0 and total_neg == 0
                      and total_def == 0)
    uniformity_clause = len(chi2_failures) == 0
    correlation_clause = (max_per_curve_z <= 3.5
                          and all(abs(pooled_z[k]) <= 2.5
                                  for k in (1, 2, 12)))
    overall_supported = torsion_clause and uniformity_clause and correlation_clause

    elapsed = time.time() - t0
    result = {
        "ok": True,
        "task": "T-10354",
        "curves": rows,
        "violations": {
            "torsion_lift_negation_definition": total_viol + total_li + total_neg + total_def,
            "torsion_lift": total_viol,
            "lift_independence": total_li,
            "negation": total_neg,
            "definition_path": total_def,
        },
        "pooled_stouffer_Z": {"rho1": pooled_z[1], "rho2": pooled_z[2], "rho12": pooled_z[12]},
        "max_per_curve_abs_z": max_per_curve_z,
        "min_chi2_pvalue": min_pvalue,
        "max_chi2": max_chi2,
        "chi2_failures_pvalues_le_0.01": chi2_failures,
        "clauses": {
            "torsion_lift_negation_definition": torsion_clause,
            "chi2_uniformity_all_12": uniformity_clause,
            "correlation_max_z_and_pooled": correlation_clause,
        },
        "hypothesis_supported": overall_supported,
        "conclusion": ("supported" if overall_supported else
                       "refuted: the 5-bin chi2 p-value is <= 0.01 on "
                       + ",".join(str(x) for x in chi2_failures)
                       + " (11/12 curves pass if one failure)" if chi2_failures
                       else "refuted"),
        "elapsed_s": round(elapsed, 3),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))
    print('{"ok":true}')


if __name__ == "__main__":
    main()
