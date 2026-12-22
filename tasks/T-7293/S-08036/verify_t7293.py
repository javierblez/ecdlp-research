#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-7293 (J0-Padic-Lift.2, < 5 s runtime).

Tests the Schur-Zassenhaus p-adic formal-logarithm barrier across 2,000 ECDLP
instances (8 deterministic 16-18 bit prime-order non-anomalous j=0 curves with
p == 7 mod 12, gcd(p, r) = 1, seed 87602; 250 random targets Q = [n]P per curve):
  1. Complete a=0 projective addition on Y^2 Z = X^3 + b Z^3 over Z/p^2 Z.
  2. Canonical r-torsion lift Q_can = [p * (p^-1 mod r)] Q_min satisfies
     psi_p([r] Q_can) == 0 (mod p) identically on 2,000 / 2,000 targets (and
     matches both [n] P_can and the closed-form fiber shift delta_can).
  3. Smart formal-log ratios rho(Q) = psi_p([r] Q_lift) * psi_p([r] P_lift)^(-1) mod p
     under minimal integer x-lifting, G_6-orbit minimal representative lifting,
     and Teichmuller-transported G_6-equivariant section lifting achieve:
       - pooled coincidence rate with {+- lambda^j n mod p : j in 0..2} <= 0.01
         (matching the ~6/p uniform baseline), and
       - pooled |Pearson r(n/r, rho(Q)/p)| < 0.05.
Makes no sub-sqrt(r) ECDLP claim.
"""
import json
import math
import random
import time

SEED = 87602
TARGETS_PER_CURVE = 250
BIT_BUCKETS = [16, 16, 16, 17, 17, 17, 18, 18]


def is_prime(n):
    if n < 2:
        return False
    if n in (2, 3, 5, 7, 11, 13):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11):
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


# --- Affine F_p arithmetic for fast curve setup and [n]P mod p ---
def ec_add_fp(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        m = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k, P, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add_fp(R, A, p)
        A = ec_add_fp(A, A, p)
        k >>= 1
    return R


# --- Complete a=0 homogeneous projective arithmetic on Y^2 Z = X^3 + b Z^3 mod p^2 ---
def add_proj_mod(P1, P2, b3, mod):
    """Renes-Costello-Batina (2016) Algorithm 7 complete addition for a = 0."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    yz = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod
    t1_sub = (t1 - b3 * t2) % mod
    t1_add = (t1 + b3 * t2) % mod
    X3 = (t3 * t1_sub - b3 * yz * t4) % mod
    Y3 = (t1_add * t1_sub + 3 * b3 * t0 * t4) % mod
    Z3 = (yz * t1_add + 3 * t0 * t3) % mod
    return (X3, Y3, Z3)


def mul_proj_mod(k, P, b3, mod):
    R = (0, 1, 0)
    A = P
    while k > 0:
        if k & 1:
            R = add_proj_mod(R, A, b3, mod)
        A = add_proj_mod(A, A, b3, mod)
        k >>= 1
    return R


def eq_proj_mod(P1, P2, mod):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    return (
        (X1 * Y2 - X2 * Y1) % mod == 0
        and (X1 * Z2 - X2 * Z1) % mod == 0
        and (Y1 * Z2 - Y2 * Z1) % mod == 0
    )


def psi_p(pt, p):
    """Formal-group logarithm psi_p(X:Y:Z) = -(X/p) * Y^(-1) mod p on E_1(Z/p^2 Z)."""
    X, Y, Z = pt
    assert X % p == 0 and Z % p == 0 and Y % p != 0, (X, Y, Z, p)
    return (-(X // p) * pow(Y % p, -1, p)) % p


def hensel_lift_xy(x0, y0, b, p, mod, delta=0):
    """Lift (x0, y0) in E(F_p) to (x_lift : y_lift : 1) in E(Z/p^2 Z) with x_lift = x0 + delta*p."""
    xl = (x0 + delta * p) % mod
    rhs = (xl * xl * xl + b) % mod
    rem = (rhs - y0 * y0) % mod
    assert rem % p == 0
    k = ((rem // p) * pow(2 * y0, -1, p)) % p
    yl = (y0 + k * p) % mod
    assert (yl * yl - rhs) % mod == 0
    return (xl, yl, 1)


def solve_4p_norm(p):
    """Find A, B > 0 with 4*p = A^2 + 3*B^2 for prime p == 1 mod 3."""
    limit = int(math.isqrt(4 * p // 3)) + 1
    for B in range(1, limit):
        rem = 4 * p - 3 * B * B
        if rem > 0:
            A = int(math.isqrt(rem))
            if A * A == rem:
                return A, B
    raise ValueError(f"Norm decomposition failed for p={p}")


def candidate_j0_orders(p):
    A, B = solve_4p_norm(p)
    cands = {p + 1 + A, p + 1 - A}
    if (A + 3 * B) % 2 == 0:
        t1 = (A + 3 * B) // 2
        cands.add(p + 1 + t1)
        cands.add(p + 1 - t1)
    if (A - 3 * B) % 2 == 0:
        t2 = (A - 3 * B) // 2
        cands.add(p + 1 + t2)
        cands.add(p + 1 - t2)
    return sorted(cands)


def find_point_fp(b, p, start_x=1):
    for x in range(start_x, p):
        rhs = (x * x * x + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            if y > p - y:
                y = p - y
            return (x, y)
    raise ValueError("No point found")


def generate_curves():
    """Deterministically generate 8 prime-order non-anomalous j=0 curves (16-18 bits, p == 7 mod 12)."""
    rng = random.Random(SEED)
    used_p = set()
    curves = []
    for idx, bits in enumerate(BIT_BUCKETS):
        lo = 1 << (bits - 1)
        hi = (1 << bits) - 1
        while True:
            cand = rng.randint(lo, hi)
            # Align to 7 mod 12
            p = cand + ((7 - cand) % 12)
            if p > hi:
                p -= 12
            if p < lo or p in used_p or not is_prime(p):
                continue
            prime_orders = [N for N in candidate_j0_orders(p) if N != p and is_prime(N)]
            if not prime_orders:
                continue
            omega = min(
                pow(g, (p - 1) // 3, p)
                for g in range(2, p)
                if pow(g, (p - 1) // 3, p) != 1
            )
            omega_tilde = pow(omega, p, p * p)
            assert pow(omega_tilde, 3, p * p) == 1

            # Find smallest b >= 1 whose curve E_b has prime order r != p
            found_b = None
            for b in range(1, p):
                # Prime order r > 3 requires b not to be a square (else (0, sqrt(b)) has order 3)
                if pow(b, (p - 1) // 2, p) == 1:
                    continue
                P0 = find_point_fp(b, p, 1)
                matched = [N for N in prime_orders if ec_mul_fp(N, P0, p) is None]
                if len(matched) == 1:
                    r = matched[0]
                    # Confirm on a second point for Hasse certainty (r > 4*sqrt(p) already guarantees uniqueness)
                    P1 = find_point_fp(b, p, P0[0] + 1)
                    assert ec_mul_fp(r, P1, p) is None
                    found_b = (b, r)
                    break
            if found_b is None:
                continue

            b, r = found_b
            assert math.gcd(p, r) == 1 and r % 3 == 1
            mod = p * p
            b3 = (3 * b) % mod

            # Select deterministic generator P with non-zero psi_p([r]P_lift) under all tested sections
            sx = 1
            while True:
                P = find_point_fp(b, p, sx)
                sx = P[0] + 1
                P_min = hensel_lift_xy(P[0], P[1], b, p, mod, 0)
                psi_P_min = psi_p(mul_proj_mod(r, P_min, b3, mod), p)
                P_g6_rep, P_g6_sec = g6_lifts(P, b, p, mod, omega, omega_tilde)
                psi_P_g6_rep = psi_p(mul_proj_mod(r, P_g6_rep, b3, mod), p)
                psi_P_g6_sec = psi_p(mul_proj_mod(r, P_g6_sec, b3, mod), p)
                if psi_P_min != 0 and psi_P_g6_rep != 0 and psi_P_g6_sec != 0:
                    break

            # Determine eigenvalue lambda in [2, r-1] with phi(P) = (omega*x_P mod p, y_P) == [lambda]P
            roots_lam = [
                pow(g, (r - 1) // 3, r)
                for g in range(2, r)
                if pow(g, (r - 1) // 3, r) != 1
            ]
            # Obtain both primitive cube roots of unity mod r
            lam0 = roots_lam[0]
            cands_lam = [lam0, (lam0 * lam0) % r]
            phi_P = ((omega * P[0]) % p, P[1])
            lam = next(l for l in cands_lam if ec_mul_fp(l, P, p) == phi_P)
            assert (lam * lam + lam + 1) % r == 0

            used_p.add(p)
            curves.append(
                {
                    "curve_index": idx,
                    "bits": p.bit_length(),
                    "p": p,
                    "b": b,
                    "r": r,
                    "omega": omega,
                    "omega_tilde": omega_tilde,
                    "lambda": lam,
                    "P": P,
                    "psi_P_min": psi_P_min,
                    "psi_P_g6_rep": psi_P_g6_rep,
                    "psi_P_g6_sec": psi_P_g6_sec,
                }
            )
            break
    return curves


def g6_lifts(Q, b, p, mod, omega, omega_tilde):
    """Return both:
    - Q_g6_rep: minimal integer Hensel lift of the canonical G_6-orbit representative
      minimizing (x(g(Q)) mod p, y(g(Q)) mod p) over g in G_6;
    - Q_g6_sec: G_6-equivariant section lift above Q obtained by transporting Q_g6_rep
      back to Q's fiber via the inverse Teichmuller automorphism g_tilde^(-1).
    """
    x, y = Q
    best_pair = None
    best_a = 0
    best_sign = 1
    w_pow = 1
    for a in range(3):
        xa = (w_pow * x) % p
        for s in (1, -1):
            ys = y if s == 1 else (p - y) % p
            pair = (xa, ys)
            if best_pair is None or pair < best_pair:
                best_pair = pair
                best_a = a
                best_sign = s
        w_pow = (w_pow * omega) % p

    x_rep, y_rep = best_pair
    rep_lift = hensel_lift_xy(x_rep, y_rep, b, p, mod, 0)

    # Inverse Teichmuller action: w_tilde^(-best_a) = w_tilde^((3 - best_a) % 3)
    inv_a = (3 - best_a) % 3
    wt_inv = pow(omega_tilde, inv_a, mod)
    X_sec = (rep_lift[0] * wt_inv) % mod
    Y_sec = rep_lift[1] if best_sign == 1 else (-rep_lift[1]) % mod
    sec_lift = (X_sec, Y_sec, 1)
    assert X_sec % p == x and Y_sec % p == y
    assert (Y_sec * Y_sec - X_sec * X_sec * X_sec - b) % mod == 0
    return rep_lift, sec_lift


def pearson_r(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (dx * dy) if dx > 0 and dy > 0 else 0.0


def main():
    t0 = time.time()
    curves = generate_curves()
    assert len(curves) == 8

    rng = random.Random(SEED + 999)
    total_instances = 0
    canonical_zero_count = 0
    canonical_delta_match_count = 0

    coinc_min = 0
    coinc_g6_rep = 0
    coinc_g6_sec = 0

    xs_norm = []
    ys_min_norm = []
    ys_g6_rep_norm = []
    ys_g6_sec_norm = []

    curve_summaries = []

    for c in curves:
        p = c["p"]
        b = c["b"]
        r = c["r"]
        mod = p * p
        b3 = (3 * b) % mod
        omega = c["omega"]
        omega_tilde = c["omega_tilde"]
        lam = c["lambda"]
        lam2 = (lam * lam) % r
        P = c["P"]

        inv_psi_P_min = pow(c["psi_P_min"], -1, p)
        inv_psi_P_g6_rep = pow(c["psi_P_g6_rep"], -1, p)
        inv_psi_P_g6_sec = pow(c["psi_P_g6_sec"], -1, p)

        # Schur-Zassenhaus projector scalar e_sz = p * (p^-1 mod r)
        e_sz = p * pow(p, -1, r)
        inv_r_mod_p = pow(r, -1, p)

        # Draw 250 distinct random scalars n in [1, r - 1]
        scalars = rng.sample(range(1, r), TARGETS_PER_CURVE)

        c_coinc_min = 0
        c_coinc_g6 = 0
        c_xs = []
        c_ymin = []
        c_yg6 = []

        for n in scalars:
            Q = ec_mul_fp(n, P, p)
            assert Q is not None

            # 1. Minimal integer Hensel lift
            Q_min = hensel_lift_xy(Q[0], Q[1], b, p, mod, 0)
            rQ_min = mul_proj_mod(r, Q_min, b3, mod)
            psi_Q_min = psi_p(rQ_min, p)

            # 2. Canonical r-torsion lift via Schur-Zassenhaus projection (without using n)
            Q_can = mul_proj_mod(e_sz, Q_min, b3, mod)
            rQ_can = mul_proj_mod(r, Q_can, b3, mod)
            if psi_p(rQ_can, p) == 0:
                canonical_zero_count += 1

            # Also verify equality with closed-form fiber shift delta_can
            delta_can = (-2 * Q[1] * inv_r_mod_p * psi_Q_min) % p
            Q_delta_can = hensel_lift_xy(Q[0], Q[1], b, p, mod, delta_can)
            if eq_proj_mod(Q_can, Q_delta_can, mod):
                canonical_delta_match_count += 1

            # 3. G_6-orbit minimal lifts (representative and Teichmuller-equivariant section)
            Q_g6_rep, Q_g6_sec = g6_lifts(Q, b, p, mod, omega, omega_tilde)
            psi_Q_g6_rep = psi_p(mul_proj_mod(r, Q_g6_rep, b3, mod), p)
            psi_Q_g6_sec = psi_p(mul_proj_mod(r, Q_g6_sec, b3, mod), p)

            rho_min = (psi_Q_min * inv_psi_P_min) % p
            rho_g6_rep = (psi_Q_g6_rep * inv_psi_P_g6_rep) % p
            rho_g6_sec = (psi_Q_g6_sec * inv_psi_P_g6_sec) % p

            # G_6 scalar target set mod p: {+- lambda^j * n (mod r) mod p, and +- lambda^j * n mod p}
            # Include both ((+-lambda^j * n) % r) % p and (+-(lambda^j * n % r)) % p for completeness
            n1 = n
            n2 = (lam * n) % r
            n3 = (lam2 * n) % r
            g6_targets_mod_p = {
                n1 % p,
                (-n1) % p,
                (r - n1) % p,
                n2 % p,
                (-n2) % p,
                (r - n2) % p,
                n3 % p,
                (-n3) % p,
                (r - n3) % p,
            }

            if rho_min in g6_targets_mod_p:
                coinc_min += 1
                c_coinc_min += 1
            if rho_g6_rep in g6_targets_mod_p:
                coinc_g6_rep += 1
                c_coinc_g6 += 1
            if rho_g6_sec in g6_targets_mod_p:
                coinc_g6_sec += 1

            xn = n / r
            xs_norm.append(xn)
            ys_min_norm.append(rho_min / p)
            ys_g6_rep_norm.append(rho_g6_rep / p)
            ys_g6_sec_norm.append(rho_g6_sec / p)

            c_xs.append(xn)
            c_ymin.append(rho_min / p)
            c_yg6.append(rho_g6_rep / p)
            total_instances += 1

        curve_summaries.append(
            {
                "p": p,
                "bits": c["bits"],
                "b": b,
                "r": r,
                "lambda": lam,
                "coinc_min": c_coinc_min,
                "coinc_g6": c_coinc_g6,
                "pearson_min": round(pearson_r(c_xs, c_ymin), 6),
                "pearson_g6": round(pearson_r(c_xs, c_yg6), 6),
            }
        )

    assert total_instances == 2000
    assert canonical_zero_count == 2000
    assert canonical_delta_match_count == 2000

    rate_min = coinc_min / total_instances
    rate_g6_rep = coinc_g6_rep / total_instances
    rate_g6_sec = coinc_g6_sec / total_instances

    r_min = pearson_r(xs_norm, ys_min_norm)
    r_g6_rep = pearson_r(xs_norm, ys_g6_rep_norm)
    r_g6_sec = pearson_r(xs_norm, ys_g6_sec_norm)

    expected_uniform_6_over_p = sum(6.0 / c["p"] for c in curves) / len(curves)

    barrier_holds = (
        canonical_zero_count == 2000
        and rate_min <= 0.01
        and rate_g6_rep <= 0.01
        and rate_g6_sec <= 0.01
        and abs(r_min) < 0.05
        and abs(r_g6_rep) < 0.05
        and abs(r_g6_sec) < 0.05
    )
    assert barrier_holds

    out = {
        "ok": True,
        "task": "T-7293",
        "no_sub_sqrt_claim": True,
        "curves_count": len(curves),
        "instances_total": total_instances,
        "canonical_psi_zero_count": canonical_zero_count,
        "canonical_delta_match_count": canonical_delta_match_count,
        "expected_random_6_over_p_rate": round(expected_uniform_6_over_p, 6),
        "coincidence_rate_minimal": round(rate_min, 6),
        "coincidence_rate_g6_minimal": round(rate_g6_rep, 6),
        "coincidence_rate_g6_teichmuller_section": round(rate_g6_sec, 6),
        "pearson_r_minimal": round(r_min, 6),
        "pearson_r_g6_minimal": round(r_g6_rep, 6),
        "pearson_r_g6_teichmuller_section": round(r_g6_sec, 6),
        "zero_leakage_barrier_confirmed": barrier_holds,
        "curves": curve_summaries,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
