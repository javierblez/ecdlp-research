#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-10753.

For the six certified non-anomalous prime-order curves
    E_p / F_p : y^2 = x^3 + x + b_p
with (p, b_p, r_p) in
    {(1009, 14, 1013), (1511, 22, 1571), (2003, 20, 2083),
     (2503, 97, 2477), (3001, 31, 3067), (4001, 27, 4019)},
this script verifies:

  (1) primality of p and r_p, #E_p(F_p) = r_p != p, and choice of the
      base point P_p with minimal x(P_p) >= 0 and 0 < y(P_p) < p/2;
  (2) for every nonzero Q = [k]P_p (k = 1..r_p-1), the canonical naive
      Hensel lift Qtilde = (x_0, ytilde_0) in Etilde(Z/p^2 Z) satisfies
      [r_p] Qtilde in the kernel of reduction E_1 with
      t([r_p] Qtilde) = -X/Y = lambda_r(Q) * p (mod p^2),
      odd symmetry lambda_r(-Q) = -lambda_r(Q) (mod p), and
      zero-sum sum_{k=1}^{r_p-1} lambda_r([k]P_p) = 0 (mod p);
  (3) the invariant-differential perturbation law
      lambda_r(Qtilde_u) - lambda_r(Qtilde) = r_p * u * (2 y_0)^(-1) (mod p)
      on 20+ distinct Q per curve and u in {1, 3, 7};
  (4) lag-1 autocorrelation C_1 and linear scalar-index correlation
      C_lin of the balanced residues v_k of lambda_r([k]P_p), compared
      with M = 40 matched odd-antisymmetric uniform random maps seeded
      by 20260800 + p, including per-curve z-scores and pooled Stouffer Z.

Group arithmetic in Etilde(Z/p^2 Z) uses projective Weierstrass
coordinates.  All intermediate reductions in a left-to-right binary
scalar multiplication by r_p are nonzero, so ordinary projective
doubling/addition is valid; at the final addition the two summands have
opposite reductions and the local parameter is extracted directly as
t(P+Q) = (x_Q - x_P)/(y_Q - y_P) mod p^2.  Only Python 3 stdlib is used.
"""

import json
import math
import random

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
M_CONTROLS = 40
SEED_BASE = 20260800
PERTURB_U = (1, 3, 7)
PERTURB_SAMPLE = 24  # at least 20 distinct points Q per curve


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(n, p):
    """Tonelli-Shanks square root mod p, or None if non-residue."""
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
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def affine_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def affine_mul(P, k, a, p):
    R = None
    B = P
    while k:
        if k & 1:
            R = affine_add(R, B, a, p)
        B = affine_add(B, B, a, p)
        k >>= 1
    return R


def find_base_point(b, p):
    """Minimal x >= 0 with a point 0 < y < p/2; return that P."""
    x = 0
    while True:
        rhs = (pow(x, 3, p) + x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            y_lo = min(y, p - y)
            if 0 < y_lo < p / 2:
                return (x, y_lo)
        x += 1


def count_order(b, p):
    """Brute-force #E_p(F_p) including the point at infinity."""
    total = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


def hensel_lift(x0, y0, b, p):
    """Canonical lift (x0, ytilde) of (x0, y0) in Etilde(Z/p^2 Z)."""
    M = p * p
    f = (pow(x0, 3, M) + x0 + b) % M
    diff = (f - (y0 * y0) % M) % M
    # diff is divisible by p modulo p^2; take the exact integer quotient
    # by choosing the representative whose residue mod p^2 is divisible by p.
    if diff % p != 0:
        raise AssertionError("Hensel lift divisibility failed")
    q = (diff // p) % p
    s = q * pow((2 * y0) % p, p - 2, p) % p
    return (x0, (y0 + p * s) % M)


# Projective coordinates on Y^2 Z = X^3 + a X Z^2 + b Z^3 over Z/M Z.
def proj_double(P, a, M):
    X, Y, Z = P
    X2 = X * X % M
    Z2 = Z * Z % M
    N = (3 * X2 + a * Z2) % M
    D = (2 * Y * Z) % M
    D2 = D * D % M
    N2 = N * N % M
    Xraw = (N2 * Z - 2 * X * D2) % M
    Zraw = D2 * Z % M
    DZ = D * Z % M
    Xnew = DZ * Xraw % M
    Znew = DZ * Zraw % M
    Ynew = (N * ((X * Zraw - Xraw * Z) % M) - Y * D * Zraw) % M
    return (Xnew, Ynew, Znew)


def proj_add(P, Q, a, M):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    A = (X2 * Z1 - X1 * Z2) % M
    B = (Y2 * Z1 - Y1 * Z2) % M
    A2 = A * A % M
    X3raw = (B * B % M) * (Z1 * Z2 % M) % M
    X3raw = (X3raw - (X1 * Z2 + X2 * Z1) * A2) % M
    Z3raw = A2 * (Z1 * Z2 % M) % M
    AZ1 = A * Z1 % M
    Xnew = AZ1 * X3raw % M
    Znew = AZ1 * Z3raw % M
    Ynew = (B * ((X1 * Z3raw - X3raw * Z1) % M) - Y1 * A * Z3raw) % M
    return (Xnew, Ynew, Znew)


def scalar_mult_local_t(P, r, a, M, p):
    """Return t([r]Ptilde) mod p^2 in E_1, for r = order of P mod p.

    Left-to-right binary scalar multiplication.  All intermediate points
    have nonzero reduction until the final addition, where the current
    accumulator has reduction -P.  At that final step we use the chord
    slope parameter t = (x_P - x_A)/(y_P - y_A) mod p^2.
    """
    bits = bin(r)[2:]
    R = P
    for bit in bits[1:]:
        R = proj_double(R, a, M)
        if bit == '1':
            # detect opposite reductions mod p (final addition)
            X1, Y1, Z1 = R
            X2, Y2, Z2 = P
            A = (X2 * Z1 - X1 * Z2) % M
            if A % p == 0 and (X1 % p) == 0 and (Z1 % p) == 0:
                raise AssertionError("unexpected earlier kernel point")
            if A % p == 0:
                B = (Y2 * Z1 - Y1 * Z2) % M
                if B % p == 0:
                    raise AssertionError("degenerate addition")
                t = A * pow(B, -1, M) % M
                if t % p != 0:
                    raise AssertionError("final t not divisible by p")
                return t
            R = proj_add(R, P, a, M)
    raise AssertionError("scalar multiplication did not end in E_1")


def lambda_from_t(t, p):
    return (t // p) % p


def balanced(x, p):
    x %= p
    return x if x <= (p - 1) // 2 else x - p


def correlations(v, r):
    n = len(v)
    assert n == r - 1
    s2 = sum(x * x for x in v)
    if s2 == 0:
        return 0.0, 0.0
    num1 = sum(v[i] * v[i + 1] for i in range(n - 1))
    c1 = num1 / s2
    mean_k = r / 2.0
    num_lin = sum((k - mean_k) * v[k - 1] for k in range(1, r))
    den_lin = sum((k - mean_k) ** 2 for k in range(1, r)) * s2
    c_lin = num_lin / math.sqrt(den_lin) if den_lin > 0 else 0.0
    return c1, c_lin


def control_correlations(r, p, n_controls, seed):
    rng = random.Random(seed)
    half = (r - 1) // 2
    c1s = []
    clins = []
    for _ in range(n_controls):
        f = [0] * r
        for k in range(1, half + 1):
            val = rng.randrange(p)
            f[k] = val
            f[r - k] = (-val) % p
        v = [balanced(f[k], p) for k in range(1, r)]
        c1, clin = correlations(v, r)
        c1s.append(c1)
        clins.append(clin)
    return c1s, clins


def sample_stats(xs):
    n = len(xs)
    mean = sum(xs) / n
    if n > 1:
        var = sum((x - mean) ** 2 for x in xs) / (n - 1)
    else:
        var = 0.0
    return mean, math.sqrt(var)


def z_score(obs, mean, std):
    if std == 0.0:
        return 0.0 if obs == mean else float("inf")
    return (obs - mean) / std


def main():
    results = {}
    all_ok = True
    pooled_z_c1 = []
    pooled_z_lin = []
    max_abs_z = 0.0

    for (p, b, r_declared) in CURVES:
        assert is_prime(p), f"p={p} not prime"
        assert is_prime(r_declared), f"r={r_declared} not prime"
        M = p * p
        a = 1
        # discriminant nonzero
        assert (4 * a ** 3 + 27 * b * b) % p != 0

        order = count_order(b, p)
        assert order == r_declared, f"order mismatch {order} != {r_declared}"
        assert r_declared != p

        P = find_base_point(b, p)
        assert (P[1] * P[1] - (P[0] ** 3 + P[0] + b)) % p == 0
        assert 0 < P[1] < p / 2
        assert affine_mul(P, r_declared, a, p) is None

        # Orbit of all nonzero points Q_k = [k]P over F_p.
        orbit = []
        Q = None
        for k in range(1, r_declared):
            Q = affine_add(Q, P, a, p)
            assert Q is not None
            orbit.append(Q)
        assert len(orbit) == r_declared - 1

        # Map point -> index in orbit for fast lookup.
        index_of = {Q: k for k, Q in enumerate(orbit, start=1)}

        lam = []
        kernel_violations = 0
        for (x0, y0) in orbit:
            lift = hensel_lift(x0, y0, b, p)
            X0, Y0 = lift
            # verify lifted point lies on curve mod p^2
            assert (Y0 * Y0 - (pow(X0, 3, M) + a * X0 + b)) % M == 0
            t = scalar_mult_local_t((X0, Y0, 1), r_declared, a, M, p)
            # t must be in p * F_p, extracting lambda
            lval = lambda_from_t(t, p)
            lam.append(lval)

        # (1) odd symmetry and zero-sum
        odd_violations = 0
        for k in range(1, r_declared):
            negQ = (orbit[k - 1][0], (-orbit[k - 1][1]) % p)
            j = index_of[negQ]
            if (lam[k - 1] + lam[j - 1]) % p != 0:
                odd_violations += 1
        zero_sum = sum(lam) % p
        zero_sum_violation = 0 if zero_sum == 0 else 1

        # (2) perturbation law on distinct sample points Q
        pert_violations = 0
        pert_tests = 0
        sample_ks = list(range(1, PERTURB_SAMPLE + 1))
        for k in sample_ks:
            x0, y0 = orbit[k - 1]
            base_t = scalar_mult_local_t(
                (hensel_lift(x0, y0, b, p)[0], hensel_lift(x0, y0, b, p)[1], 1),
                r_declared, a, M, p)
            base_lam = lambda_from_t(base_t, p)
            inv_2y0 = pow((2 * y0) % p, p - 2, p)
            for u in PERTURB_U:
                xu = (x0 + u * p) % M
                yu = hensel_lift(xu, y0, b, p)[1]
                assert (yu * yu - (pow(xu, 3, M) + a * xu + b)) % M == 0
                tu = scalar_mult_local_t((xu, yu, 1), r_declared, a, M, p)
                lu = lambda_from_t(tu, p)
                expected = (r_declared * u * inv_2y0) % p
                if (lu - base_lam) % p != expected:
                    pert_violations += 1
                pert_tests += 1

        # (3) statistics
        v = [balanced(x, p) for x in lam]
        c1_obs, clin_obs = correlations(v, r_declared)
        c1_ctrl, clin_ctrl = control_correlations(
            r_declared, p, M_CONTROLS, SEED_BASE + p)
        m1, s1 = sample_stats(c1_ctrl)
        ml, sl = sample_stats(clin_ctrl)
        z1 = z_score(c1_obs, m1, s1)
        zl = z_score(clin_obs, ml, sl)
        pooled_z_c1.append(z1)
        pooled_z_lin.append(zl)
        max_abs_z = max(max_abs_z, abs(z1), abs(zl))

        curve_ok = (
            odd_violations == 0
            and zero_sum_violation == 0
            and pert_violations == 0
            and abs(z1) <= 3.0
            and abs(zl) <= 3.0
        )
        all_ok = all_ok and curve_ok
        results[str(p)] = {
            "b": b, "r": r_declared,
            "P": list(P),
            "points_checked": len(lam),
            "odd_violations": odd_violations,
            "zero_sum": zero_sum,
            "zero_sum_violations": zero_sum_violation,
            "perturbation_tests": pert_tests,
            "perturbation_violations": pert_violations,
            "C1_obs": c1_obs,
            "C1_mean_control": m1,
            "C1_std_control": s1,
            "z_C1": z1,
            "Clin_obs": clin_obs,
            "Clin_mean_control": ml,
            "Clin_std_control": sl,
            "z_Clin": zl,
            "curve_ok": curve_ok,
        }

    n = len(CURVES)
    Z_pool_c1 = sum(pooled_z_c1) / math.sqrt(n)
    Z_pool_lin = sum(pooled_z_lin) / math.sqrt(n)
    pooled_ok = abs(Z_pool_c1) <= 2.5 and abs(Z_pool_lin) <= 2.5
    all_ok = all_ok and pooled_ok

    out = {
        "ok": bool(all_ok),
        "task": "T-10753",
        "curves": results,
        "max_abs_z": max_abs_z,
        "Z_pool_C1": Z_pool_c1,
        "Z_pool_Clin": Z_pool_lin,
        "pooled_ok": pooled_ok,
    }
    print(json.dumps(out, sort_keys=True))
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
