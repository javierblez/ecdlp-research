#!/usr/bin/env python3
"""
T-9678 (D-08): Formal-group parameter distribution of r-multiples of minimal Hensel lifts
on non-anomalous prime-order E(F_p) mod p^2.

Implements:
- Exact Legendre point counting verifying |E_i(F_{p_i})| = r_i != p_i and deterministic
  minimal-x, minimal-y in [0, (p_i - 1)/2] generator P_i on all 4 curves E1..E4.
- Branch-free Renes-Costello-Batina (RCB-2016, Algorithm 1) complete projective addition
  over Z/p^2Z (zero divisions; handles all points including E_1(Z/p^2Z) and O = (0:1:0)),
  cross-checked against affine F_p addition and projective curve equation mod p^2.
- Direct unreduced scalar multiplication R_k = r_i * Lift(kP_i) mod p_i^2 for ALL
  k in {1, ..., r_i - 1} on all 4 curves (39,836 total points), verifying R_k in E_{i,1}
  (p | X_k, p not| Y_k, p^2 | Z_k) and extracting l_i(k) = ((-X_k / Y_k) / p_i) mod p_i.
- Exact algebraic cross-checks on 100% of points:
    (a) Exact anti-symmetry l_i(r_i - k) == (-l_i(k)) mod p_i (from Lift(-Q) == -Lift(Q));
    (b) Exact Z/pZ x Z/rZ splitting against the unique r_i-torsion lift hat_P_i.
- Computes Pearson correlation rho_i(k, l_i(k)), 10-bin chi^2_i (df=9), and zero-rate.
- Emits flat timing-free ECDLP_RESULT_JSON on last stdout line; timings on stderr only.
"""
import json
import math
import sys
import time

CURVES = [
    ("E1", 4001, 1, 27, 4019),
    ("E2", 8009, 1, 77, 7919),
    ("E3", 12007, 1, 28, 12043),
    ("E4", 16001, 1, 26, 15859),
]


def is_prime(n: int) -> bool:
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


def ec_add_fp(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def rcb_add(P, Q, a: int, b3: int, mod: int):
    """Renes-Costello-Batina (2016) Algorithm 1 complete projective addition mod `mod`."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % mod
    Z3 = (a * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (a * (t0 - t2)) % mod
    t4 = (t4 + t2) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_mul(k: int, P, a: int, b3: int, mod: int):
    """Exact unreduced projective scalar multiplication via RCB-2016."""
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = rcb_add(R, Q, a, b3, mod)
        Q = rcb_add(Q, Q, a, b3, mod)
        k >>= 1
    return R


def on_curve_proj(P, a: int, b: int, mod: int) -> bool:
    X, Y, Z = P
    lhs = (Y * Y * Z) % mod
    rhs = (X * X * X + a * X * Z * Z + b * Z * Z * Z) % mod
    return lhs == rhs


def minimal_hensel_lift(x: int, y: int, a: int, b: int, p: int):
    """
    Minimal Hensel lift (x_tilde : y_tilde : 1) mod p^2:
      x_tilde = x, y_tilde = (y + t*p) mod p^2 where
      2*y*t == (x^3 + a*x + b - y^2) / p (mod p).
    """
    num = x * x * x + a * x + b - y * y
    assert num % p == 0
    q = (num // p) % p
    t = (q * pow((2 * y) % p, -1, p)) % p
    p2 = p * p
    return (x, (y + t * p) % p2, 1)


def count_points_and_min_gen(p: int, a: int, b: int):
    sq = {}
    for y in range(1, (p - 1) // 2 + 1):
        sq[(y * y) % p] = y
    cnt = 1
    gen = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
            if gen is None:
                gen = (x, 0)
        elif rhs in sq:
            cnt += 2
            if gen is None:
                gen = (x, sq[rhs])
    return cnt, gen


def pearson_corr(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = sum((x - mx) ** 2 for x in xs)
    dy = sum((y - my) ** 2 for y in ys)
    return num / math.sqrt(dx * dy)


def main():
    t0 = time.perf_counter()
    violations = 0
    total_points = 0
    splitting_checks = 0
    antisym_checks = 0
    rcb_fp_checks = 0
    exceed_count = 0

    result = {
        "ok": False,
        "curves_tested": len(CURVES),
    }

    print("=== T-9678: FORMAL-GROUP PARAMETER l_i(k) OF r_i * Lift(kP_i) MOD p_i^2 ===")

    for cid, p, a, b, r in CURVES:
        tc0 = time.perf_counter()
        assert is_prime(p) and is_prime(r) and r != p
        assert (4 * a * a * a + 27 * b * b) % p != 0
        cnt, P = count_points_and_min_gen(p, a, b)
        assert cnt == r and P[1] != 0
        p2 = p * p
        b3 = (3 * b) % p2

        # Compute unique r-torsion lift hat_P of P via [p * (p^{-1} mod r)] * Lift(P)
        P_lift = minimal_hensel_lift(P[0], P[1], a, b, p)
        assert on_curve_proj(P_lift, a, b, p2)
        p_inv_r = pow(p, -1, r)
        hat_P = rcb_mul(p * p_inv_r, P_lift, a, b3, p2)
        assert on_curve_proj(hat_P, a, b, p2)
        # Verify hat_P reduces to P mod p and [r]hat_P == O mod p^2
        invZ_p = pow(hat_P[2] % p, -1, p)
        assert (hat_P[0] * invZ_p) % p == P[0] and (hat_P[1] * invZ_p) % p == P[1]
        r_hat_P = rcb_mul(r, hat_P, a, b3, p2)
        assert r_hat_P[0] % p2 == 0 and r_hat_P[1] % p != 0 and r_hat_P[2] % p2 == 0

        # Enumerate k = 1 .. r-1 on E(F_p) and compute direct R_k = r * Lift(kP) mod p^2
        # PLUS cross-check against Z/pZ x Z/rZ splitting via hat_Q_k = k * hat_P
        ls = [0] * (r - 1)
        cur_fp = None
        cur_hat = (0, 1, 0)
        bins = [0] * 10
        zero_cnt = 0

        for k in range(1, r):
            cur_fp = ec_add_fp(cur_fp, P, a, p)
            cur_hat = rcb_add(cur_hat, hat_P, a, b3, p2)
            assert cur_fp is not None
            xk, yk = cur_fp

            # Verify RCB mod p agrees with affine F_p on first 50 points per curve
            if k <= 50:
                invZ = pow(cur_hat[2] % p, -1, p)
                if (cur_hat[0] * invZ) % p != xk or (cur_hat[1] * invZ) % p != yk:
                    violations += 1
                rcb_fp_checks += 1

            # Minimal Hensel lift of kP
            Q_lift = minimal_hensel_lift(xk, yk, a, b, p)
            if not on_curve_proj(Q_lift, a, b, p2):
                violations += 1

            # Direct unreduced R_k = r * Q_lift mod p^2
            R_k = rcb_mul(r, Q_lift, a, b3, p2)
            Xk, Yk, Zk = R_k
            if not (on_curve_proj(R_k, a, b, p2) and Xk % p == 0 and Yk % p != 0 and Zk % p2 == 0):
                violations += 1
            tk = (-Xk * pow(Yk, -1, p2)) % p2
            if tk % p != 0:
                violations += 1
            lk = (tk // p) % p
            ls[k - 1] = lk
            total_points += 1

            # Cross-check Z/pZ x Z/rZ splitting: R_k == r * (Q_lift - cur_hat) in E_1(Z/p^2Z)
            neg_hat = (cur_hat[0], (-cur_hat[1]) % p2, cur_hat[2])
            delta = rcb_add(Q_lift, neg_hat, a, b3, p2)
            if delta[0] % p != 0 or delta[1] % p == 0 or delta[2] % p2 != 0:
                violations += 1
            td = (-delta[0] * pow(delta[1], -1, p2)) % p2
            if td % p != 0 or ((r * (td // p)) % p) != lk:
                violations += 1
            splitting_checks += 1

            bins[(10 * lk) // p] += 1
            if lk == 0:
                zero_cnt += 1

        # Verify unreduced [r]P == O over F_p
        assert ec_add_fp(cur_fp, P, a, p) is None

        # Cross-check exact anti-symmetry l(r - k) == (-l(k)) mod p on all pairs
        half = (r - 1) // 2
        for k in range(1, half + 1):
            if (ls[k - 1] + ls[r - 1 - k]) % p != 0:
                violations += 1
            antisym_checks += 1

        ks = list(range(1, r))
        rho = pearson_corr(ks, ls)
        # Exact bin expected counts under Uniform({0..p-1}) and equal N/10
        n_obs = r - 1
        exp_eq = n_obs / 10.0
        chi2 = sum((b_cnt - exp_eq) ** 2 / exp_eq for b_cnt in bins)
        zero_rate = zero_cnt / n_obs
        exceeds = (abs(rho) >= 0.08) or (chi2 >= 27.877)
        if exceeds:
            exceed_count += 1

        dt = time.perf_counter() - tc0
        print(
            f"{cid} (p={p:5d}, r={r:5d}, P={str(P):9s}): "
            f"rho={rho:+.6f} (|rho|>=0.08:{abs(rho)>=0.08}) | "
            f"chi2={chi2:6.3f} (>=27.877:{chi2>=27.877}) | "
            f"zeros={zero_cnt}/{n_obs} ({zero_rate:.6f}, exp {1/p:.6f}) | bins={bins}"
        )
        print(f"[timing] {cid} ({n_obs} points) took {dt:.3f}s", file=sys.stderr)

        result[f"{cid}_p"] = p
        result[f"{cid}_r"] = r
        result[f"{cid}_gen_x"] = P[0]
        result[f"{cid}_gen_y"] = P[1]
        result[f"{cid}_rho"] = round(rho, 6)
        result[f"{cid}_chi2"] = round(chi2, 6)
        result[f"{cid}_zero_count"] = zero_cnt
        result[f"{cid}_zero_rate"] = round(zero_rate, 6)
        result[f"{cid}_exceeds_threshold"] = exceeds

    elapsed = time.perf_counter() - t0
    print(f"[timing] T-9678 total elapsed: {elapsed:.3f}s", file=sys.stderr)

    verdict = "CONFIRMED" if exceed_count >= 3 else "REFUTED"
    ok = (
        violations == 0
        and total_points == sum(r - 1 for _, _, _, _, r in CURVES)
        and splitting_checks == total_points
    )
    result.update({
        "ok": ok,
        "violations": violations,
        "total_points_checked": total_points,
        "splitting_checks": splitting_checks,
        "antisym_checks": antisym_checks,
        "rcb_fp_checks": rcb_fp_checks,
        "curves_exceeding_threshold": exceed_count,
        "verdict": verdict,
    })

    print(
        f"\nVerdict: {verdict} ({exceed_count}/4 curves meet |rho|>=0.08 or chi2>=27.877; "
        f"violations={violations}, points={total_points}, splitting={splitting_checks}, "
        f"antisym={antisym_checks})"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
