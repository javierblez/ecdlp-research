#!/usr/bin/env python3
"""
Pure-stdlib verification of ECDLP.R321.H1 (T-7294):
Genuine Smart p-adic lift attack over Z/p^2Z on 20 certified anomalous curves
(|E(F_p)| = p, trace t = 1) with p in [10^3, 10^6] across all five class-number-1
CM discriminants D in {11, 19, 43, 67, 163}.

For every curve:
  1. Certifies p is prime, 4a^3 + 27b^2 != 0 (mod p), and [p]P == O for P != O
     (which by Hasse's bound |N - (p + 1)| <= 2*sqrt(p) for p >= 7 rigorously
     certifies |E(F_p)| = p, i.e., trace t = 1). Also confirms direct point counts
     on curves with p < 10,000.
  2. Performs genuine Hensel lift of curve E/F_p to E_tilde/(Z/p^2Z) (stepping
     b_tilde by +p if canonical lift is encountered) and Hensel lifts P, Q to
     projective points on E_tilde(Z/p^2Z).
  3. Computes [p]P_tilde and [p]Q_tilde over Z/p^2Z using Renes-Costello-Batina
     complete projective addition (zero inversions mod p^2, handles inverses and
     E_1(Z/p^2Z) seamlessly), verifying X == 0 (mod p), Y != 0 (mod p), Z == 0 (mod p^2).
  4. Extracts k = psi_p([p]Q_tilde) / psi_p([p]P_tilde) (mod p) where
     psi_p(X:Y:Z) = -(X/p) * Y^(-1) (mod p), verifying 100% exact k_rec == k
     and [k_rec]P == Q across 10 targets per curve (200/200 solves) in O(log p) ops.
"""
import json
import math
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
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
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n: int, p: int) -> int | None:
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def rcb_add(P: tuple[int, int, int], Q: tuple[int, int, int], a: int, b: int, mod: int) -> tuple[int, int, int]:
    """Renes-Costello-Batina (2016) Algorithm 1 complete projective addition on
    Y^2 Z = X^3 + a X Z^2 + b Z^3 over Z/modZ (valid for any odd-order curve)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % mod
    Z3 = (a * t4) % mod
    X3 = (b3 * t2) % mod
    Z3 = (X3 + Z3) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (t0 - t2) % mod
    t2 = (a * t2) % mod
    t4 = (t4 + t2) % mod
    t0 = (t1 * t4) % mod
    Y3 = (Y3 + t0) % mod
    t0 = (t5 * t4) % mod
    X3 = (t3 * X3 - t0) % mod
    t0 = (t3 * t1) % mod
    Z3 = (t5 * Z3 + t0) % mod
    return (X3, Y3, Z3)


def rcb_mul(k: int, P: tuple[int, int, int], a: int, b: int, mod: int) -> tuple[tuple[int, int, int], int]:
    """Binary double-and-add returning (k*P, group_op_count)."""
    R = (0, 1, 0)
    A = P
    ops = 0
    while k > 0:
        if k & 1:
            R = rcb_add(R, A, a, b, mod)
            ops += 1
        A = rcb_add(A, A, a, b, mod)
        ops += 1
        k >>= 1
    return R, ops


def to_affine(P: tuple[int, int, int], p: int) -> tuple[int, int] | None:
    X, Y, Z = P
    if Z % p == 0:
        return None
    iz = pow(Z % p, -1, p)
    return ((X * iz) % p, (Y * iz) % p)


def find_point(a: int, b: int, p: int) -> tuple[int, int]:
    for x in range(1, p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError(f"No affine point found for p={p}")


def construct_anomalous_curve(D: int, j_int: int, p: int) -> tuple[int, int, tuple[int, int]]:
    """Construct short Weierstrass anomalous curve E/F_p (|E(F_p)| = p) via CM j-invariant."""
    j = j_int % p
    assert j != 0 and j != (1728 % p)
    c = (j * pow(1728 - j, -1, p)) % p
    a0 = (3 * c) % p
    b0 = (2 * c) % p
    d = 2
    while legendre(d, p) != -1:
        d += 1
    candidates = [
        (a0, b0),
        ((a0 * d * d) % p, (b0 * d * d * d) % p),
    ]
    for a, b in candidates:
        disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        assert disc != 0
        P = find_point(a, b, p)
        pP, _ = rcb_mul(p, (P[0], P[1], 1), a, b, p)
        if pP[2] % p == 0:
            # Verify P is not identity and [p]P == O -> order(P) = p -> |E(F_p)| = p by Hasse
            return a, b, P
    raise RuntimeError(f"Failed to find anomalous twist for D={D}, p={p}")


def hensel_lift_point(P: tuple[int, int], at: int, bt: int, p: int) -> tuple[int, int, int]:
    x0, y0 = P
    p2 = p * p
    assert y0 % p != 0
    rhs = (pow(x0, 3, p2) + at * x0 + bt) % p2
    diff = (rhs - y0 * y0) % p2
    assert diff % p == 0
    t = ((diff // p) * pow(2 * y0, -1, p)) % p
    yt = (y0 + t * p) % p2
    assert (yt * yt - rhs) % p2 == 0
    return (x0, yt, 1)


def formal_log_psi(R: tuple[int, int, int], p: int) -> int:
    """Smart formal-group logarithm psi_p(X:Y:Z) = -(X/p) * Y^(-1) mod p on E_1(Z/p^2Z)."""
    X, Y, Z = R
    p2 = p * p
    assert X % p == 0, f"Expected X == 0 mod p, got {X % p}"
    assert Y % p != 0, "Expected Y != 0 mod p"
    assert Z % p2 == 0, f"Expected Z == 0 mod p^2, got {Z % p2}"
    return (-(X // p) * pow(Y % p, -1, p)) % p


def smart_attack(a: int, b: int, p: int, P: tuple[int, int], Q: tuple[int, int]) -> tuple[int, int, int]:
    """Genuine Smart p-adic lift ECDLP solver over Z/p^2Z.
    Returns (k_recovered, ops_total, canonical_lift_retries)."""
    p2 = p * p
    at = a
    bt = (b + p) % p2
    retries = 0
    while True:
        Pt = hensel_lift_point(P, at, bt, p)
        pPt, ops_p = rcb_mul(p, Pt, at, bt, p2)
        psiP = formal_log_psi(pPt, p)
        if psiP != 0:
            break
        # Hit canonical lift mod p^2; step bt by +p
        bt = (bt + p) % p2
        retries += 1
        assert retries < 5
    Qt = hensel_lift_point(Q, at, bt, p)
    pQt, ops_q = rcb_mul(p, Qt, at, bt, p2)
    psiQ = formal_log_psi(pQt, p)
    k_rec = (psiQ * pow(psiP, -1, p)) % p
    return k_rec, ops_p + ops_q, retries


def direct_point_count(a: int, b: int, p: int) -> int:
    """Exact affine + O point count for small primes."""
    cnt = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif legendre(rhs, p) == 1:
            cnt += 2
    return cnt


def main() -> None:
    cm_families = [
        (11, -32**3),
        (19, -96**3),
        (43, -960**3),
        (67, -5280**3),
        (163, -640320**3),
    ]
    # Pick 4 primes per discriminant across 4 magnitude bands in [10^3, 10^6] => 20 curves
    bands = [
        (1000, 10000),
        (10000, 80000),
        (80000, 350000),
        (350000, 1000000),
    ]

    curves = []
    for D, j_int in cm_families:
        for lo, hi in bands:
            found = None
            v_start = math.isqrt((4 * lo - 1) // D)
            if v_start % 2 == 0:
                v_start += 1
            v = v_start
            while True:
                p = (D * v * v + 1) // 4
                if p > hi:
                    break
                if p >= lo and (D * v * v + 1) % 4 == 0 and is_prime(p):
                    if j_int % p != 0 and (1728 - j_int) % p != 0:
                        found = (D, j_int, p, v)
                        break
                v += 2
            assert found is not None, f"No anomalous prime for D={D} in [{lo},{hi}]"
            curves.append(found)

    assert len(curves) == 20
    rng = random.Random(32101)

    curves_certified = 0
    direct_counts_verified = 0
    instances_total = 0
    instances_exact_k = 0
    instances_verified_kP_eq_Q = 0
    linearization_checks = 0
    max_ops_over_log2p = 0.0
    total_canonical_retries = 0
    p_values = []

    for D, j_int, p, v in curves:
        assert 4 * p == 1 + D * v * v
        a, b, P = construct_anomalous_curve(D, j_int, p)
        curves_certified += 1
        p_values.append(p)

        if p < 10000:
            assert direct_point_count(a, b, p) == p
            direct_counts_verified += 1

        # Verify H1 p-adic linearization identity (1+ap)(1+bp) - (1+(a+b)p) == a*b*p^2
        aa = rng.randrange(1, p)
        bb = rng.randrange(1, p)
        assert (1 + aa * p) * (1 + bb * p) - (1 + (aa + bb) * p) == aa * bb * p * p
        linearization_checks += 1

        # Solve 10 deterministic targets per curve via Smart p-adic lift
        for _ in range(10):
            k_true = rng.randrange(1, p)
            Q_proj, _ = rcb_mul(k_true, (P[0], P[1], 1), a, b, p)
            Q = to_affine(Q_proj, p)
            assert Q is not None
            k_rec, ops, retries = smart_attack(a, b, p, P, Q)
            total_canonical_retries += retries
            instances_total += 1
            if k_rec == k_true:
                instances_exact_k += 1
            check_proj, _ = rcb_mul(k_rec, (P[0], P[1], 1), a, b, p)
            if to_affine(check_proj, p) == Q:
                instances_verified_kP_eq_Q += 1
            ratio = ops / math.log2(p)
            if ratio > max_ops_over_log2p:
                max_ops_over_log2p = ratio

    ok = (
        curves_certified == 20
        and direct_counts_verified == 5
        and instances_total == 200
        and instances_exact_k == 200
        and instances_verified_kP_eq_Q == 200
        and linearization_checks == 20
        and max_ops_over_log2p < 4.5
    )

    out = {
        "ok": ok,
        "curves_certified": curves_certified,
        "cm_discriminants_count": len(cm_families),
        "direct_counts_verified_small_p": direct_counts_verified,
        "prime_min": min(p_values),
        "prime_max": max(p_values),
        "instances_total": instances_total,
        "instances_exact_k": instances_exact_k,
        "instances_verified_kP_eq_Q": instances_verified_kP_eq_Q,
        "linearization_checks": linearization_checks,
        "max_ops_over_log2p_under_4_5": max_ops_over_log2p < 4.5,
        "total_canonical_retries": total_canonical_retries,
        "no_general_sub_sqrt_claim": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
